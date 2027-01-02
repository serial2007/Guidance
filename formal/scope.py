"""Inventory project function bodies and call sites from a native Ninja build.

This is a coverage report, not a proof. Indirect calls and Qt meta-object
connections are intentionally left unresolved. Do not count a caller as
verified just because it invokes a checked function.
"""
from pathlib import Path
import collections
from functools import lru_cache
import hashlib
import json
import os
import shlex
import subprocess

from clang import cindex as cx
if __package__:
    from . import circuit
else:
    import circuit


ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / 'src'
BUILD = Path(os.environ.get("GUIDANCE_FORMAL_BUILD", ROOT / "build")).resolve()
SUFFIXES = {".h", ".hh", ".hpp", ".hxx", ".inl", ".inc", ".cpp", ".cc", ".cxx", ".c"}
KERNELS = {'editkernel.h', 'renderkernel.h', 'typingkernel.h', 'markupkernel.h',
           'clipboardkernel.h', 'delimiterkernel.h', 'draftkernel.h'}


def source_stamp():
    digest = hashlib.sha256()
    digest.update(Path(__file__).read_bytes())
    digest.update(Path(circuit.__file__).read_bytes())
    digest.update((ROOT/"CMakeLists.txt").read_bytes())
    for base in (SOURCE, ROOT/"third_party/qmarkdowntextedit", ROOT/"cmake"):
        for path in sorted(base.rglob("*")):
            if path.is_file() and (path.suffix.lower() in SUFFIXES or path.suffix == ".cmake"):
                digest.update(str(path.relative_to(ROOT)).encode())
                digest.update(path.read_bytes())
    digest.update(subprocess.check_output(["ninja","-t","commands","Guidance"], cwd=BUILD))
    digest.update(subprocess.check_output(["clang++","--version"]))
    return digest.hexdigest()


def belongs(node):
    file = node.location.file
    return file and file.name.startswith(str(SOURCE) + '/')


def functions(cursor):
    for child in cursor.get_children():
        if not belongs(child):
            continue
        if child.kind in (cx.CursorKind.CLASS_DECL, cx.CursorKind.STRUCT_DECL,
                          cx.CursorKind.NAMESPACE, cx.CursorKind.CLASS_TEMPLATE,
                          cx.CursorKind.LINKAGE_SPEC):
            yield from functions(child)
        if child.kind in (cx.CursorKind.CXX_METHOD, cx.CursorKind.FUNCTION_DECL,
                          cx.CursorKind.FUNCTION_TEMPLATE, cx.CursorKind.CONSTRUCTOR,
                          cx.CursorKind.DESTRUCTOR, cx.CursorKind.CONVERSION_FUNCTION):
            if child.is_definition():
                yield child


def location(f):
    path = Path(f.location.file.name).relative_to(ROOT)
    return f'{path}:{f.location.line}:{f.location.column}'


def identifier(f):
    scope = []
    while f and f.kind != cx.CursorKind.TRANSLATION_UNIT:
        if f.spelling:
            scope.append(f.spelling)
        f = f.semantic_parent
    return '::'.join(reversed(scope))


def signature(f):
    # The qualified name alone erases overloads, cv/ref qualifiers and
    # implicit receivers. A method's receiver is part of its input state.
    params = [{'name': p.spelling, 'type': p.type.spelling}
              for p in f.get_children() if p.kind == cx.CursorKind.PARM_DECL]
    method = f.semantic_parent.kind in (cx.CursorKind.CLASS_DECL, cx.CursorKind.STRUCT_DECL,
                                        cx.CursorKind.CLASS_TEMPLATE)
    return {'symbol': f.get_usr(), 'type': f.type.spelling,
            'receiver': identifier(f.semantic_parent) if method and not f.is_static_method() else None,
            'parameters': params}


@lru_cache(maxsize=None)
def source_bytes(filename):
    return Path(filename).read_bytes()


def evidence(node):
    start, end = node.extent.start, node.extent.end
    if not start.file or not end.file or start.file.name != end.file.name or end.offset <= start.offset:
        return {"extent": None, "digest": None}
    raw = source_bytes(start.file.name)[start.offset:end.offset]
    return {"extent": [start.line, end.line], "digest": hashlib.sha256(raw).hexdigest()}


def calls_in(f, owner, symbol):
    # A callback's arguments are independent of the arguments of the
    # function registering it. Keep the old aggregate for comparison and
    # also give each lambda its own signature and direct calls.
    children = []
    direct = []
    aggregate = []

    def visit(node):
        if node.kind == cx.CursorKind.LAMBDA_EXPR and belongs(node):
            index = len(children)
            name = f'{owner}::callback_{index}'
            key = f'{symbol}/lambda/{index}'
            nested = calls_in(node, name, key)
            args = [p for p in node.get_children() if p.kind == cx.CursorKind.PARM_DECL]
            nested.update(name=name, symbol=key, receiver=name, definition=location(node),
                          type=node.type.spelling,
                          parameters=[{'name': p.spelling, 'type': p.type.spelling} for p in args])
            children.append(nested)
            aggregate.extend(nested['calls'])
            return
        if node.kind == cx.CursorKind.CALL_EXPR:
            ref = node.referenced
            entry = [node.location.line, identifier(ref) if ref else None]
            direct.append(entry)
            aggregate.append(entry)
        for child in node.get_children():
            visit(child)

    for child in f.get_children():
        visit(child)
    return {'calls': aggregate, 'direct': direct, 'callbacks': children, **evidence(f)}


def inventory():
    commands = subprocess.check_output(['ninja', '-t', 'commands', 'Guidance'], text=True)
    compiler = cx.Index.create()
    resource = subprocess.check_output(['clang++', '-print-resource-dir'], text=True).strip()
    records = {}
    units = {}
    commands = [shlex.split(s) for s in commands.splitlines() if ' -c ' in s]
    for args in sorted(commands, key=lambda a: not a[-1].endswith('/app/main.cpp')):
        path = Path(args[-1]).resolve()
        if SOURCE not in path.parents or path.suffix.lower() not in {'.cpp', '.cc', '.cxx', '.c'}:
            continue
        flags = args[1:args.index('-MD')] + ['-resource-dir', resource]
        tu = compiler.parse(str(path), args=flags)
        errors = [str(d) for d in tu.diagnostics if d.severity >= cx.Diagnostic.Error]
        if errors:
            raise RuntimeError('\n'.join(errors[:5]))
        includes = {Path(item.include.name).resolve() for item in tu.get_includes()}
        units[path.relative_to(ROOT).as_posix()] = sorted(
            name.relative_to(ROOT).as_posix() for name in includes if SOURCE in name.parents)
        for f in functions(tu.cursor):
            loc = location(f)
            if loc in records:
                continue
            name = identifier(f)
            records[loc] = {'name': name, **signature(f), **calls_in(f, name, f.get_usr()),
                            'kernel': Path(f.location.file.name).name in KERNELS}
            if not name.startswith("SourceEdit::Edit::") and any(
                    circuit.port_name(t) for _,t in records[loc]["calls"]):
                records[loc]["wires"]=circuit.connections(f,identifier)
        print(path.name, len(records), flush=True)
    (BUILD/"formal-includes.json").write_text(json.dumps(units, sort_keys=True))
    return records


def routes(records, terminals):
    """Least backwards closure of the call relation, with witnesses.

    Overloads with the same qualified name are intentionally unioned.
    A syntactic call inside a lambda marks the defining function, even if
    the lambda is only registered there. This cannot discover all targets
    of indirect calls. The returned paths are obligations, not proofs.
    """
    incoming = collections.defaultdict(list)
    for location, f in records.items():
        for line, callee in f['calls']:
            if callee:
                incoming[callee].append((f['name'], location, line))
    result = {target: [] for target in sorted(terminals)}
    pending = collections.deque(result)
    while pending:
        target = pending.popleft()
        for caller, where, line in sorted(incoming[target]):
            if caller in result:
                continue
            result[caller] = [{'definition': where, 'line': line, 'callee': target}, *result[target]]
            pending.append(caller)
    return result


def write_scope(records):
    root = 'SourceEdit::Edit::install'
    if not any(v['name'] == root for v in records.values()):
        raise RuntimeError('Missing the source publication primitive')
    source = routes(records, {root})
    # Find every transition from outside the private implementation to
    # a routine that can reach installation, not just one path per caller.
    boundary = []
    for loc, f in records.items():
        if f['name'].startswith('SourceEdit::Edit::'):
            continue
        for line, target in f['calls']:
            if target in source and target.startswith('SourceEdit::Edit::'):
                boundary.append({'caller': f['name'], 'definition': loc, 'line': line, 'callee': target})
    # Keep the conservative call graph, but give each possible overload a
    # distinct obligation. A name-level path is not a typed call witness.
    signatures = {loc: {k: v for k, v in f.items() if k not in ('calls', 'direct', 'callbacks', 'kernel', 'extent', 'digest')}
                  for loc, f in records.items() if f['name'] in source}
    report = {'source': source, 'publication_boundary': boundary, 'entry_signatures': signatures}
    path = BUILD/'formal-writers.json'
    path.write_text(json.dumps(report, ensure_ascii=False, indent=1))
    print('Static source closure (names):', len(source))
    print('Candidate source definitions (overloads separated):', len(signatures))
    print('Calls entering publishing Edit methods:', len(boundary), path)


if __name__ == '__main__':
    os.chdir(BUILD)
    stamp = source_stamp()
    records = inventory()
    if not records:
        raise RuntimeError('No C++ bodies found')
    path = BUILD/'formal-scope.json'
    path.write_text(json.dumps(records, ensure_ascii=False, indent=1))
    by_area = collections.Counter(k.split('/')[1] for k in records)
    print('By directory:', dict(by_area))
    print('Direct kernel definitions:', sum(x['kernel'] for x in records.values()))
    print('All project definitions in the native target:', len(records), path)
    write_scope(records)
    if source_stamp()!=stamp:
        raise RuntimeError("The source changed during native entry extraction")
    (BUILD/"formal-scope.stamp").write_text(stamp+" "+hashlib.sha256(path.read_bytes()).hexdigest()+
        " "+hashlib.sha256((BUILD/"formal-includes.json").read_bytes()).hexdigest())
