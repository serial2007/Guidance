"""Inventory project function bodies and call sites from a native Ninja build.

This is a coverage report, not a proof. Indirect calls and Qt meta-object
connections are intentionally left unresolved. Do not count a caller as
verified just because it invokes a checked function.
"""
from pathlib import Path
import collections
import json
import os
import shlex
import subprocess

from clang import cindex as cx


ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / 'src'
BUILD = ROOT / 'build'
KERNELS = {'editkernel.h', 'renderkernel.h'}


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


def inventory():
    commands = subprocess.check_output(['ninja', '-t', 'commands', 'Guidance'], text=True)
    compiler = cx.Index.create()
    resource = subprocess.check_output(['clang++', '-print-resource-dir'], text=True).strip()
    records = {}
    commands = [shlex.split(s) for s in commands.splitlines() if ' -c ' in s]
    for args in sorted(commands, key=lambda a: not a[-1].endswith('/app/main.cpp')):
        path = Path(args[-1]).resolve()
        if SOURCE not in path.parents or path.suffix != '.cpp':
            continue
        flags = args[1:args.index('-MD')] + ['-resource-dir', resource]
        tu = compiler.parse(str(path), args=flags)
        errors = [str(d) for d in tu.diagnostics if d.severity >= cx.Diagnostic.Error]
        if errors:
            raise RuntimeError('\n'.join(errors[:5]))
        for f in functions(tu.cursor):
            loc = location(f)
            if loc in records:
                continue
            calls = []
            for node in f.walk_preorder():
                if node.kind != cx.CursorKind.CALL_EXPR:
                    continue
                ref = node.referenced
                target = identifier(ref) if ref else None
                calls.append([node.location.line, target])
            records[loc] = {'name': identifier(f), **signature(f), 'calls': calls,
                            'kernel': Path(f.location.file.name).name in KERNELS}
        print(path.name, len(records), flush=True)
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
    signatures = {loc: {k: v for k, v in f.items() if k not in ('calls', 'kernel')}
                  for loc, f in records.items() if f['name'] in source}
    report = {'source': source, 'publication_boundary': boundary, 'entry_signatures': signatures}
    path = BUILD/'formal-writers.json'
    path.write_text(json.dumps(report, ensure_ascii=False, indent=1))
    print('Static source closure (names):', len(source))
    print('Candidate source definitions (overloads separated):', len(signatures))
    print('Calls entering publishing Edit methods:', len(boundary), path)


if __name__ == '__main__':
    os.chdir(BUILD)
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
