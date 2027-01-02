"""Compile verified decisions directly from the production Clang AST.

Run from any directory. Requires Python, clang++ and Rocq Corelib 9.x.
The supported subset is deliberately total and small: pure return
expressions over bool and nonnegative sizes, with short-circuit control.
Allow lvalue reads, paired bool promotions and lossless unsigned widening.
Reject every unchecked subtraction.
"""
import hashlib
import json
from concurrent.futures import ThreadPoolExecutor, as_completed
import re
from pathlib import Path
import shutil
import subprocess
import tempfile
if __package__:
    from . import provenance
    from .publication import extract_publication, extract_clock
    from .anchors import extract_anchors, extract_projection_guard
    from .native import CLANG, declaration, extract_program
    from .pieces import extract_pieces, extract_reload
    from .notification import extract_restriction
    from .ime import extract_ime
    from .padding import extract_padding
    from .draft import extract_draft
    from .delimiter import extract_delimiter
    from .entries import extract_entries, prepare_build
    from .scope import source_stamp
    from .lvs import extract_wiring
    from .qtnotice import extract_slices, extract_guards
    from .planned import extract_planned
    from .erasure import extract_erasure
    from .scopes import extract_scopes
    from .fencedinput import extract_fence_writer
    from .syntaxsource import extract_entities, extract_vocabulary
    from .mathscope import extract_math_scope, extract_receipts
    from .gridscan import extract_grid_scan
    from .location import extract_payload, extract_location, extract_writer, extract_continuation
    from .ownerpath import extract_owner_path
    from .recoverypath import extract_recovery_path
    from .viewproperties import extract_view_properties
    from .structural import extract_structural
    from .paintpass import extract_paint
    from .highlight import extract_highlight, extract_preedit_position, extract_grid_repair, extract_leading
    from .decoration import extract_decoration
    from .inkrange import extract_ink
    from .linkwire import extract_attributes
    from .imagelabel import extract_labels
    from .containerscope import extract_container_scope
    from .inlinescope import extract_inline_scope, extract_target
    from .reloadmapping import extract_reload_mapping
    from .imagebase import extract_image_base
    from .markuptoken import extract_token
    from .inlineboundaries import extract_boundaries
    from .semantics import extract_semantics
    from .cellshield import extract_cell_shield
    from .cellcuts import extract_cell_cuts
    from .gridcommand import extract_grid_command
    from .fields import extract_field
    from .tableframe import extract_table_frame
    from .cellspelling import extract_cell_spelling
    from .cellfield import extract_cell_field
    from .inlinecode import extract_inline_code
    from .emphasis import extract_emphasis
    from .containerrepair import extract_container_repair
    from .recovery import extract_recovery
    from .series import extract_series
    from .refhistory import extract_ref_history
    from .refprojection import extract_ref_projection
    from .refcandidates import extract_candidates
    from .references import extract_references, extract_search
    from .cellparagraph import extract_paragraphs
    from .tableappend import extract_append
    from .blockexit import extract_exit
    from .history_entry import extract_history_entry
    from .source_call import extract_source_call
    from .scriptface import extract_script_face
    from .typography import extract_typography
    from .history import extract_transfer, extract_replay
    from .rank import extract_rank
    from .prefix import extract_prefix
    from .resident import extract_resident
    from .avl import extract_avl
    from .rowedit import extract_rows
    from .address import extract_address
    from .offsets import extract_offsets
    from .adjacent import extract_merge
    from .grants import extract_grants, extract_origins, extract_gaps, extract_binding
    from .gaproute import extract_gap_route
    from .metadata import extract_metadata, extract_field_ranges
    from .legacyfooter import extract_legacy_footer
    from .tableanchors import extract_table_anchors
    from .wire import extract_wire, extract_signature
    from .projection import extract_projection
    from .clipboard import extract_clipboard
    from .clipboardtransfer import extract_clipboard_transfer
    from .clipboardcopy import extract_clipboard_copy
    from .clipboardpolicy import extract_clipboard_policy
    from .layoutpolicy import extract_layout_policy
    from .viewport import extract_install
    from .frames import extract_frames
    from .placement import extract_placement
    from .deferred import extract_deferred
    from .middle import extract_middle
    from .fences import extract_fence_program
    from .commands import extract_commands, extract_dependencies
    from .writeexec import extract_write_exec
    from .editedblocks import extract_blocks
    from .receiptplan import extract_receipt_plan
    from .styledwire import extract_styled_wire
    from .anchor import extract_anchor, extract_anchor_guard
    from .authoring import extract_authoring, extract_readable_label
    from .fragment import extract_fragment
    from .tablehistory import extract_table_history
    from .horizontal import extract_rule
    from .ruleowner import extract_rule_owner
    from .fastpath import extract_fast
    from .selectiontrack import extract_selection_track
    from .escape import extract_escape
    from .dropinput import extract_drop
    from .webmarkup import extract_web
    from .columns import extract_columns
    from .separators import extract_separators
    from .rowlayout import extract_row_layout
    from .switchmapping import extract_switch_mapping
    from .originpage import extract_pages
    from .noteorder import extract_notes
    from .originupdate import extract_update
    from .paragraph import extract_paragraph
    from .webformula import extract_web_formula
    from .ruby import extract_readings
    from .nesting import extract_nesting
    from .rotation import extract_rotation
    from .objectruns import extract_object_runs
    from .publictext import extract_public
    from .codegroup import extract_code_group
    from .callbacks import extract_callbacks
    from .htmlmask import extract_mask
    from .parserbytes import extract_parser_bytes
    from .framebreak import extract_frame_break
else:
    import provenance
    from publication import extract_publication, extract_clock
    from anchors import extract_anchors, extract_projection_guard
    from native import CLANG, declaration, extract_program
    from pieces import extract_pieces, extract_reload
    from notification import extract_restriction
    from ime import extract_ime
    from padding import extract_padding
    from draft import extract_draft
    from delimiter import extract_delimiter
    from entries import extract_entries, prepare_build
    from scope import source_stamp
    from lvs import extract_wiring
    from qtnotice import extract_slices, extract_guards
    from planned import extract_planned
    from erasure import extract_erasure
    from scopes import extract_scopes
    from fencedinput import extract_fence_writer
    from syntaxsource import extract_entities, extract_vocabulary
    from mathscope import extract_math_scope, extract_receipts
    from gridscan import extract_grid_scan
    from location import extract_payload, extract_location, extract_writer, extract_continuation
    from ownerpath import extract_owner_path
    from recoverypath import extract_recovery_path
    from viewproperties import extract_view_properties
    from structural import extract_structural
    from paintpass import extract_paint
    from highlight import extract_highlight, extract_preedit_position, extract_grid_repair, extract_leading
    from decoration import extract_decoration
    from inkrange import extract_ink
    from linkwire import extract_attributes
    from imagelabel import extract_labels
    from containerscope import extract_container_scope
    from inlinescope import extract_inline_scope, extract_target
    from reloadmapping import extract_reload_mapping
    from imagebase import extract_image_base
    from markuptoken import extract_token
    from inlineboundaries import extract_boundaries
    from semantics import extract_semantics
    from cellshield import extract_cell_shield
    from cellcuts import extract_cell_cuts
    from gridcommand import extract_grid_command
    from fields import extract_field
    from tableframe import extract_table_frame
    from cellspelling import extract_cell_spelling
    from cellfield import extract_cell_field
    from inlinecode import extract_inline_code
    from emphasis import extract_emphasis
    from containerrepair import extract_container_repair
    from recovery import extract_recovery
    from series import extract_series
    from refhistory import extract_ref_history
    from refprojection import extract_ref_projection
    from refcandidates import extract_candidates
    from references import extract_references, extract_search
    from cellparagraph import extract_paragraphs
    from tableappend import extract_append
    from blockexit import extract_exit
    from history_entry import extract_history_entry
    from source_call import extract_source_call
    from scriptface import extract_script_face
    from typography import extract_typography
    from history import extract_transfer, extract_replay
    from rank import extract_rank
    from prefix import extract_prefix
    from resident import extract_resident
    from avl import extract_avl
    from rowedit import extract_rows
    from address import extract_address
    from offsets import extract_offsets
    from adjacent import extract_merge
    from grants import extract_grants, extract_origins, extract_gaps, extract_binding
    from gaproute import extract_gap_route
    from metadata import extract_metadata, extract_field_ranges
    from legacyfooter import extract_legacy_footer
    from tableanchors import extract_table_anchors
    from wire import extract_wire, extract_signature
    from projection import extract_projection
    from clipboard import extract_clipboard
    from clipboardtransfer import extract_clipboard_transfer
    from clipboardcopy import extract_clipboard_copy
    from clipboardpolicy import extract_clipboard_policy
    from layoutpolicy import extract_layout_policy
    from viewport import extract_install
    from frames import extract_frames
    from placement import extract_placement
    from deferred import extract_deferred
    from middle import extract_middle
    from fences import extract_fence_program
    from commands import extract_commands, extract_dependencies
    from writeexec import extract_write_exec
    from editedblocks import extract_blocks
    from receiptplan import extract_receipt_plan
    from styledwire import extract_styled_wire
    from anchor import extract_anchor, extract_anchor_guard
    from authoring import extract_authoring, extract_readable_label
    from fragment import extract_fragment
    from tablehistory import extract_table_history
    from horizontal import extract_rule
    from ruleowner import extract_rule_owner
    from fastpath import extract_fast
    from selectiontrack import extract_selection_track
    from escape import extract_escape
    from dropinput import extract_drop
    from webmarkup import extract_web
    from columns import extract_columns
    from separators import extract_separators
    from rowlayout import extract_row_layout
    from switchmapping import extract_switch_mapping
    from originpage import extract_pages
    from noteorder import extract_notes
    from originupdate import extract_update
    from paragraph import extract_paragraph
    from webformula import extract_web_formula
    from ruby import extract_readings
    from nesting import extract_nesting
    from rotation import extract_rotation
    from objectruns import extract_object_runs
    from publictext import extract_public
    from codegroup import extract_code_group
    from callbacks import extract_callbacks
    from htmlmask import extract_mask
    from parserbytes import extract_parser_bytes
    from framebreak import extract_frame_break

ROOT = Path(__file__).resolve().parents[1]
KERNEL = ROOT / "src/document/editkernel.h"


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def conjuncts(node, variables, guards):
    if node.get("opcode") == "&&":
        a, b = node["inner"]
        left = conjuncts(a, variables, guards)
        return left + conjuncts(b, variables, guards + left)
    return (translate(node, variables, guards),)


def type_name(n):
    ty = n["type"]
    return ty.get("desugaredQualType", ty["qualType"])


def unsigned_sum_bound(n):
    """Conservative upper bound from Clang's unsigned promotions.

    A widened result does not rescue a sum that wrapped before promotion.
    Check each addition at its own width. Reject unknown leaves.
    """
    ty = type_name(n)
    width = {"unsigned int":32, "unsigned long long":64}.get(ty)
    require(width is not None, ("non-unsigned sum", ty))
    k = n["kind"]
    if k == "IntegerLiteral":
        v = int(n["value"])
    elif k == "DeclRefExpr" and n["referencedDecl"]["kind"] == "ParmVarDecl":
        v = (1 << width) - 1
    elif k in ("ImplicitCastExpr", "ParenExpr"):
        v = unsigned_sum_bound(n["inner"][0])
    elif k == "BinaryOperator" and n["opcode"] == "+":
        v = sum(unsigned_sum_bound(a) for a in n["inner"])
    else:
        raise ValueError(f"unbounded unsigned operand {k}")
    require(0 <= v < (1 << width), f"unsigned addition may wrap in {ty}")
    return v


def translate(node, variables, guards=()):
    kind = node["kind"]
    children = node.get("inner", [])
    if kind == "CXXBoolLiteralExpr":
        return "true" if node["value"] else "false"
    if kind == "IntegerLiteral":
        # Include bounded document dimensions and the full UTF-16 unit range.
        require(0 <= int(node["value"]) <= 65535 and node["type"]["qualType"] == "unsigned long long", node)
        return node["value"]
    if kind == "ConditionalOperator":
        test, yes, no = children
        cond = translate(test, variables, guards)
        lhs = translate(yes, variables, guards + ((cond,) + conjuncts(test, variables, guards)
                        if test.get("opcode") == "&&" else (cond,)))
        rhs = translate(no, variables, guards + ("not " + cond,))
        return f"(if {cond} then {lhs} else {rhs})"
    if kind == "ParenExpr":
        return translate(children[0], variables, guards)
    if kind == "DeclRefExpr":
        decl = node["referencedDecl"]
        require(decl["kind"] in ("ParmVarDecl","EnumConstantDecl") and decl["id"] in variables, decl)
        return decl["name"]
    if kind == "CallExpr":
        callee,*args=children
        require(callee.get("castKind")=="FunctionToPointerDecay",callee)
        ref,=callee["inner"]
        decl=ref["referencedDecl"]
        # Only earlier, completely translated definitions in this header
        # are admissible. No external helper becomes an uninterpreted axiom.
        require(decl["kind"]=="FunctionDecl" and decl["id"] in variables,decl)
        return "("+decl["name"]+" "+" ".join(translate(a,variables,guards) for a in args)+")"
    if kind == "ImplicitCastExpr" and node["castKind"] == "LValueToRValue":
        return translate(children[0], variables, guards)
    if kind == "ImplicitCastExpr" and node["castKind"] == "IntegralCast" and (
            type_name(children[0]), type_name(node)) == ("unsigned int", "unsigned long long"):
        return translate(children[0], variables, guards)
    if kind == "UnaryOperator" and node["opcode"] == "!":
        return "(negb " + translate(children[0], variables, guards) + ")"
    require(kind == "BinaryOperator", node)
    op = node["opcode"]
    # C++ promotes both bool operands to int before equality. This is
    # injective on {false,true}. Do not generalize to other conversions.
    if op=="==" and all(x.get("castKind")=="IntegralCast" and
            x["type"]["qualType"]=="int" and len(x["inner"])==1 and
            x["inner"][0]["type"]["qualType"]=="bool" for x in children):
        a,b=(translate(x["inner"][0],variables,guards) for x in children)
        return f"(if {a} then {b} else negb {b})"
    left = translate(children[0], variables, guards)
    right = translate(children[1], variables, guards + (conjuncts(children[0], variables, guards) if op == "&&" else ()))
    if op == "-":
        require(f"(Nat.leb {right} {left})" in guards or f"(Nat.ltb {right} {left})" in guards or
                (right == "1" and f"not (Nat.eqb {left} 0)" in guards),
                "unsigned subtraction may wrap")
    if op == "+":
        if not (right == "1" and any(g.startswith(f"(Nat.ltb {left} ") for g in guards)):
            unsigned_sum_bound(node)
    if op in (">", ">="):
        op = "<" if op == ">" else "<="
        left, right = right, left
    name = {"&&": "andb", "||": "orb", "<=": "Nat.leb",
            "==": "Nat.eqb", "-": "Nat.sub", "+": "Nat.add", "<": "Nat.ltb"}[op]
    return f"({name} {left} {right})"


def translate_header(path, namespace):
    ast = json.loads(subprocess.check_output([
        *CLANG, "-x", "c++", "-Wno-pragma-once-outside-header",
        "-fsyntax-only", "-Xclang", "-ast-dump=json", str(path)]))
    ns, = [n for n in ast["inner"] if n.get("name") == namespace]
    if any(a.get("type", {}).get("qualType") == "unsigned int"
           for f in ns["inner"] for a in f.get("inner", ()) if a.get("kind") == "ParmVarDecl"):
        subprocess.run([*CLANG, "-x", "c++", "-fsyntax-only", "-"], check=True, text=True,
                       input="static_assert(~0U == 4294967295ULL && ~0ULL == 18446744073709551615ULL);")
    declarations = []
    translated = set()
    result_types = {"bool":"bool", "Size":"nat"}
    for f in ns["inner"]:
        if f["kind"] == "StaticAssertDecl":
            # Evaluated by the same clang -fsyntax-only invocation.
            continue
        if f["kind"] == "TypeAliasDecl":
            require(f["name"] == "Size" and f["type"]["qualType"] == "unsigned long long", f)
            continue
        if f["kind"] == "EnumDecl":
            # Only distinct constructors with no assigned values or aliases.
            cases=f["inner"]
            require(f.get("scopedEnumTag")=="class" and cases and
                    all(k["kind"]=="EnumConstantDecl" and not k.get("inner") for k in cases), f)
            declarations.append("Inductive "+f["name"]+" := "+" | ".join(k["name"] for k in cases)+".")
            translated.update(k["id"] for k in cases)
            result_types[f["name"]]=f["name"]
            continue
        result_name=f["type"]["qualType"].partition(" (")[0]
        require(f["kind"] == "FunctionDecl" and f["constexpr"] and result_name in result_types, f)
        *args, block = f["inner"]
        ret, = block["inner"]
        require(block["kind"] == "CompoundStmt" and ret["kind"] == "ReturnStmt", block)
        expr, = ret["inner"]
        body = translate(expr, translated | {a["id"] for a in args})
        provenance.observe(path, f, namespace+"::"+f["name"], "expression")
        translated.add(f["id"])
        params = " ".join("({} : {})".format(
            a["name"], {"Size": "nat", "unsigned int":"nat", "bool": "bool"}[a["type"]["qualType"]]) for a in args)
        result = result_types[result_name]
        declarations.append(f'Definition {f["name"]} {params} : {result} := {body}.')
    return "\n".join(declarations) + "\n"


def layers():
    # Use the actual template argument order. Plain overlays splice the
    # caller's extra passes between Selection and Caret.
    ids = dict(re.findall(r"(\w+)\s*=\s*(\d+)", (ROOT/"src/document/render.h").read_text()
                          .split("enum class Layer {")[1].split("};")[0]))
    def order(name):
        return re.findall(r"pass<Layer::(\w+)>|(extra\.\.\.,)",
                          (ROOT/"src/editor"/name).read_text())
    def passes(name, extra=()):
        return [v for layer, hole in order(name) for v in (extra if hole else [ids[layer]])]
    body = passes("writingpage.h")
    source = passes("monopaint.h", passes("markdownsourceedit.h"))
    return "".join("Definition " + n + " : list nat := " + " :: ".join(order_) + " :: nil.\n"
                   for n, order_ in [("bodyPasses", body), ("sourcePasses", source)])


def extract():
    return (translate_header(KERNEL, "EditKernel") +
            translate_header(KERNEL.with_name("renderkernel.h"), "RenderKernel") + layers())


def check_isolation(out):
    """Examine reachable executable terms, not the text of the theorem."""
    shutil.copyfile(ROOT/"formal/compare/Independence.v",out/"Independence.v")
    subprocess.run(["rocq","compile","-q","Independence.v"],cwd=out,check=True)
    forbidden={"send","intent","expectPayload","reopen","referenceRows","coldInk","requireAll"}
    for name in ("live_only","rows_only"):
        interface=(out/(name+".mli")).read_text()
        names=set(re.findall(r"^val (\w+)\s*:",interface,re.M))
        required={"windowRows","spliceRows","localWrite","imeRows"}
        if name=="live_only":
            required.update({"changeRoot","performAll","receive","repaint","openFile"})
        else:
            forbidden.update({"changeRoot","encode","blockString"})
        require(required<=names, ("missing live projection",required-names))
        require(not names & forbidden, ("reference dependency",names & forbidden))
    print("Live program and row projection have no dependency on the reference answers.",flush=True)


def check_kernel(out, files):
    """Fail on additional trusted assumptions, even outside the selected root.

    The summary is produced by the independent checker for all requested
    libraries. Do not infer absence of axioms from vernacular or from the
    exit status of rocq check, which accepts well-typed declarations.
    """
    run = subprocess.run(["rocq", "check", "-silent", "-o", *reversed(files)],
                         cwd=out, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(run.stdout, end="", flush=True)
    run.check_returncode()
    header, marker, fields = run.stdout.partition("CONTEXT SUMMARY")
    require(marker and not header.strip(), "unexpected kernel diagnostics or missing context")
    lines = [line.strip() for line in fields.splitlines() if line.strip()]
    require(lines and set(lines[0]) == {"="}, "unrecognized Rocq context format")
    expected = [
        "* Theory: Set is predicative",
        "* Theory: Rewrite rules are not allowed",
        "* Axioms: <none>",
        "* Constants/Inductives relying on type-in-type: <none>",
        "* Constants/Inductives relying on unsafe (co)fixpoints: <none>",
        "* Inductives whose positivity is assumed: <none>",
        "* Inductives relying on indices not mattering:",
    ]
    require(lines[1:1+len(expected)] == expected,
            "review kernel context before accepting this derivation")
    indices = lines[1+len(expected):]
    require(sorted(indices) == ["Corelib.Init.Datatypes.eq_true", "Corelib.Init.Logic.eq"],
            ("unexpected index assumptions", indices))
    (out/"kernel-context.txt").write_text(run.stdout)


def proof_inputs():
    """Identify the native inventory, all extraction scripts and proof sources."""
    formal = ROOT / "formal"
    extras = {p for d in (formal,ROOT/"verification") for p in d.rglob("*.v") if p.parent!=d}
    require(extras == {formal/"compare"/n for n in ("Export.v","Independence.v")},
            ("unaccounted proof sources",extras))
    for source in extras:
        # Extraction drivers contain no theorem declarations.
        stripped = re.sub(r"\(\*.*?\*\)", "", source.read_text(), flags=re.S)
        for line in re.split(r"\.\s*(?:\n|$)",stripped):
            require(not line.strip() or line.strip().startswith(
                ("From Corelib Require ", "Require Import ", "Extraction ", "Extract ")),
                ("non-extraction command",source,line))
    files = [p for p in formal.glob("*.v")]
    files += [p for p in formal.rglob("*.py") if "__pycache__" not in p.parts]
    files += sorted((ROOT/"verification").glob("*.v"))
    files += [*extras, formal/"audit/proofgraph.ml", formal/"audit/report.html"]
    return {"native":source_stamp(), "inputs":{
        p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(files)
    }}


def require_same_inputs(expected):
    current = proof_inputs()
    if current != expected:
        names = sorted(set(expected["inputs"]) | set(current["inputs"]))
        changes = [name for name in names if expected["inputs"].get(name) != current["inputs"].get(name)]
        if current["native"] != expected["native"]:
            changes.insert(0, "native sources or compilation commands")
        raise ValueError(("proof inputs changed during verification", changes))


def write_manifest(out, files, generators, snapshot, dest):
    require_same_inputs(snapshot)
    hashes = {f:hashlib.sha256((out/(f+".v")).read_bytes()).hexdigest() for f in files}
    for name in set(files)-set(generators):
        require(snapshot["inputs"]["formal/"+name+".v"] == hashes[name], ("unstable proof",name))
    # Include the translated terms, without sharing a generated .vo
    # between separate runs. A human can inspect or recheck each carrier.
    generated = dest / "generated"
    generated.mkdir(exist_ok=True)
    for name in generators:
        shutil.copyfile(out/(name+".v"),generated/(name+".v"))
    report = {**snapshot, "modules":hashes, "order":files, "generated":sorted(generators),
              "rocq":subprocess.check_output(["rocq","--version"],text=True).strip()}
    (dest/"manifest.json").write_text(json.dumps(report, indent=2, sort_keys=True)+"\n")


def main():
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare",action="store_true",
                        help="after checking, compare the extracted parser with GuidanceReader")
    parser.add_argument("--audit",type=Path,metavar="DIRECTORY",
                        help="export proof terms and dependency index after Rocq verification")
    parser.add_argument("--image", type=Path,default=ROOT/"build/verification",
                        help="path to a current verification/run.py output")
    parser.add_argument("--jobs",type=int,default=3,help="parallel Clang processes")
    options=parser.parse_args()
    if options.jobs < 1:
        parser.error("--jobs must be positive")
    import resource
    soft,hard=resource.getrlimit(resource.RLIMIT_STACK)
    if soft!=resource.RLIM_INFINITY:
        wanted=max(soft,128*1024*1024)
        resource.setrlimit(resource.RLIMIT_STACK,(wanted if hard==resource.RLIM_INFINITY else min(wanted,hard),hard))
    prepare_build()
    snapshot = proof_inputs()
    with tempfile.TemporaryDirectory(prefix="guidance-rocq-") as folder:
        out = Path(folder)
        # The same class definition supplies both the edit and external
        # refresh paths. Parse each header in a fresh compiler invocation.
        edit = declaration("SourceEdit::Edit", complete=True)
        generators = {
            "FenceWriter": extract_fence_writer,
            "NativeEntries": extract_entries,
            "Clipboard": extract_clipboard,
            "ClipboardTransferProgram": extract_clipboard_transfer,
            "ClipboardCopyProgram": extract_clipboard_copy,
            "ClipboardPolicyProgram": extract_clipboard_policy,
            "LayoutPolicyProgram": extract_layout_policy,
            "TypographyProgram": lambda: extract_typography(translate_header, KERNEL.with_name("typographykernel.h")),
            "RenderPolicy": lambda: translate_header(KERNEL.with_name("renderpolicy.h"), "RenderPolicy"),
            "EffectProgram": lambda: translate_header(KERNEL.with_name("effectkernel.h"), "EffectKernel"),
            "WriteExec": lambda: extract_write_exec(edit),
            "BlockWriteProgram": lambda: translate_header(KERNEL.with_name("blockwritekernel.h"), "BlockWriteKernel"),
            "EditedProgram": extract_blocks,
            "ReceiptProgram": extract_receipt_plan,
            "AuthoringProgram": extract_authoring,
            "LabelProgram": extract_readable_label,
            "StyledWireProgram": extract_styled_wire,
            "AnchorWireProgram": extract_anchor,
            "AnchorGuardProgram": extract_anchor_guard,
            "FragmentProgram": extract_fragment,
            "TableHistoryProgram": extract_table_history,
            "BreakProgram": extract_frame_break,
            "RuleProgram": lambda: extract_rule(translate_header,KERNEL.with_name("rulekernel.h")),
            "RuleOwnerProgram": extract_rule_owner,
            "PasteProgram": lambda: translate_header(KERNEL.with_name("clipboardkernel.h"), "ClipboardKernel"),
            "DropKernel": lambda: translate_header(KERNEL.with_name("dropkernel.h"),"DropKernel"),
            "HighlightKernel": lambda: translate_header(KERNEL.with_name("highlightkernel.h"),"HighlightKernel"),
            "WebKernel": lambda: translate_header(KERNEL.with_name("webkernel.h"),"WebKernel"),
            "ColumnKernel": lambda: translate_header(KERNEL.with_name("columnkernel.h"),"ColumnKernel"),
            "ColumnProgram": extract_columns,
            "SeparatorProgram": extract_separators,
            "RowLayout": extract_row_layout,
            "SwitchMappingProgram": lambda: extract_switch_mapping(translate_header,KERNEL.with_name("switchkernel.h")),
            "PageProgram": extract_pages,
            "NoteProgram": extract_notes,
            "PageUpdate": extract_update,
            "ParagraphKernel": lambda: translate_header(KERNEL.with_name("paragraphkernel.h"),"ParagraphKernel"),
            "ParagraphProgram": extract_paragraph,
            "PasteFormulaKernel": lambda: translate_header(KERNEL.with_name("pasteformulakernel.h"),"PasteFormulaKernel"),
            "WebFormulaProgram": extract_web_formula,
            "ReadingProgram": extract_readings,
            "NestingProgram": extract_nesting,
            "RotationProgram": extract_rotation,
            "ObjectRuns": extract_object_runs,
            "PublicKernel": lambda: translate_header(KERNEL.with_name("publickernel.h"),"PublicKernel"),
            "PublicProgram": extract_public,
            "CodeGroupProgram": extract_code_group,
            "ReadingKernel": lambda: translate_header(KERNEL.with_name("readingkernel.h"),"ReadingKernel"),
            "WebProgram": extract_web,
            "DropProgram": extract_drop,
            "LiteralProgram": lambda: translate_header(KERNEL.with_name("literalkernel.h"), "LiteralKernel"),
            "MarkupProgram": lambda: translate_header(KERNEL.with_name("markupkernel.h"), "MarkupKernel"),
            "ScopeProgram": lambda: translate_header(KERNEL.with_name("scopekernel.h"), "ScopeKernel"),
            "ScopeNative": extract_scopes,
            "NativeSyntax": extract_vocabulary,
            "NativeEntities": extract_entities,
            "CellSelectionKernel": lambda: translate_header(KERNEL.with_name("cellselectionkernel.h"),"CellSelectionKernel"),
            "ReloadProgram": extract_reload_mapping,
            "ReloadKernel": lambda: translate_header(KERNEL.with_name("reloadkernel.h"),"ReloadKernel"),
            "ImageBaseProgram": extract_image_base,
            "TokenProgram": extract_token,
            "BoundaryKernel": lambda: translate_header(KERNEL.with_name("boundarykernel.h"),"BoundaryKernel"),
            "BoundaryProgram": extract_boundaries,
            "SemanticKernel": lambda: translate_header(KERNEL.with_name("semantickernel.h"),"SemanticKernel"),
            "SemanticProgram": extract_semantics,
            "CellShieldProgram": extract_cell_shield,
            "CellCutsProgram": extract_cell_cuts,
            "GridCommandProgram": extract_grid_command,
            "FieldProgram": lambda: extract_field(translate_header),
            "TableFrameProgram": extract_table_frame,
            "CellSpellingProgram": extract_cell_spelling,
            "CellFieldProgram": extract_cell_field,
            "CodeSpanProgram": extract_inline_code,
            "EmphasisProgram": extract_emphasis,
            "ContainerRepairProgram": extract_container_repair,
            "RepairKernel": lambda: translate_header(KERNEL.with_name("repairkernel.h"), "RepairKernel"),
            "RecoveryProgram": extract_recovery,
            "SeriesProgram": extract_series,
            "RefHistoryProgram": extract_ref_history,
            "RefProjectionProgram": extract_ref_projection,
            "RefCandidatesProgram": extract_candidates,
            "ReferenceProgram": extract_references,
            "ReferenceSearch": extract_search,
            "CellParagraphProgram": extract_paragraphs,
            "AppendProgram": extract_append,
            "BlockExitProgram": extract_exit,
            "ContainerProgram": extract_container_scope,
            "InlineProgram": lambda: extract_inline_scope(translate_header),
            "TargetRowsProgram": extract_target,
            "FormulaGuard": lambda: translate_header(KERNEL.with_name("formulaguard.h"),"FormulaGuard"),
            "HtmlKernel": lambda: translate_header(KERNEL.with_name("htmlkernel.h"),"HtmlKernel"),
            "FastProgram": extract_fast,
            "SelectionTrackProgram": lambda: extract_selection_track(translate_header, KERNEL.with_name("selectiontrackkernel.h")),
            "EscapeKernel": lambda: translate_header(KERNEL.with_name("escapekernel.h"),"EscapeKernel"),
            "EscapeProgram": extract_escape,
            "CallbackProgram": extract_callbacks,
            "HtmlProgram": extract_mask,
            "ParserBytesProgram": extract_parser_bytes,
            "OwnerKernel": lambda: translate_header(KERNEL.with_name("ownerkernel.h"), "OwnerKernel"),
            "OwnerPath": extract_owner_path,
            "RecoveryPath": extract_recovery_path,
            "ViewProgram": extract_view_properties,
            "StructuralProgram": extract_structural,
            "PaintPassProgram": extract_paint,
            "HighlightProgram": extract_highlight,
            "LeadingProgram": extract_leading,
            "PreeditPosition": extract_preedit_position,
            "GridRepairProgram": extract_grid_repair,
            "DecorationProgram": extract_decoration,
            "InkRangeProgram": extract_ink,
            "LinkWireProgram": lambda: extract_attributes(translate_header,KERNEL.with_name("linkkernel.h")),
            "ImageLabelProgram": lambda: extract_labels(translate_header,KERNEL.with_name("imagelabelkernel.h")),
            "LocationProgram": lambda: translate_header(KERNEL.with_name("locationkernel.h"), "LocationKernel"),
            "LocationLoop": extract_location,
            "PayloadProgram": extract_payload,
            "FormulaWriterProgram": extract_writer,
            "ContinuationProgram": extract_continuation,
            "MathKernel": lambda: translate_header(KERNEL.with_name("mathkernel.h"), "MathKernel"),
            "MathProgram": extract_math_scope,
            "GridScanProgram": extract_grid_scan,
            "FormulaReceiptsProgram": extract_receipts,
            "TypingProgram": lambda: translate_header(KERNEL.with_name("typingkernel.h"), "TypingKernel"),
            "DraftProgram": lambda: translate_header(KERNEL.with_name("draftkernel.h"), "DraftKernel"),
            "DraftMove": extract_draft,
            "DelimiterProgram": extract_delimiter,
            "PlanProgram": extract_planned,
            "QtSliceProgram": extract_slices,
            "DeliveryProgram": extract_guards,
            "ErasureProgram": extract_erasure,
            "HistoryEntryProgram": extract_history_entry,
            "SourceCallProgram": extract_source_call,
            "ScriptFaceProgram": extract_script_face,
            "Native": lambda: extract_program() + extract_publication(edit),
            "ClockProgram": lambda: extract_clock(edit),
            "Kernel": lambda: extract() + extract_install(),
            "FrameProgram": extract_frames,
            "PlacementProgram": extract_placement,
            "DeferredProgram": extract_deferred,
            "MiddleProgram": extract_middle,
            "FenceProgram": extract_fence_program,
            "CommandProgram": extract_commands,
            "DependencyProgram": extract_dependencies,
            "Transfer": extract_transfer,
            "ReplayProgram": extract_replay,
            "Notice": extract_restriction,
            "IMEProgram": extract_ime,
            "PaddingProgram": extract_padding,
            "Anchor": extract_anchors,
            "ProjectionGuard": extract_projection_guard,
            "RankProgram": extract_rank,
            "PrefixProgram": extract_prefix,
            "SyntaxProgram": extract_resident,
            "WeightProgram": lambda: extract_rank(weighted=True),
            "TreeProgram": extract_avl,
            "Edges": extract_rows,
            "AddressProgram": extract_address,
            "OffsetProgram": extract_offsets,
            "MergeProgram": extract_merge,
            "GrantProgram": lambda: extract_grants(edit),
            "GapProgram": lambda: extract_gaps(edit),
            "GapBinding": lambda: extract_binding(edit),
            "GapRoute": extract_gap_route,
            "Origins": lambda: extract_origins(edit),
            "Metadata": extract_metadata,
            "FieldIntervals": extract_field_ranges,
            "LegacyProgram": extract_legacy_footer,
            "TableAnchors": extract_table_anchors,
            "WireProgram": extract_wire,
            "Projected": extract_projection,
            "ByteProgram": extract_signature,
            "Pieces": lambda: extract_pieces(edit) + extract_reload(edit),
        }
        with ThreadPoolExecutor(max_workers=options.jobs) as jobs:
            bindings = {}
            results = {name: jobs.submit(provenance.capture,make) for name, make in generators.items()}
            # Both views use the same stamped Clang inventory. Do not race
            # two scans or read an old inventory during generation.
            def wires():
                results["NativeEntries"].result()
                return extract_wiring()
            results["WriteNative"] = jobs.submit(provenance.capture,wires)
            pending = {result:name for name,result in results.items()}
            errors = []
            try:
                for result in as_completed(pending):
                    name = pending[result]
                    try:
                        term, bindings[name] = result.result()
                    except Exception as error:
                        error.add_note(f"Clang translation failed for {name}")
                        errors.append(error)
                        print(f"Translation failed for {name}: {str(error)[:250]}", flush=True)
                        continue
                    (out / (name + ".v")).write_text(term)
                    if len(bindings)%10==0 or len(bindings)==len(results):
                        print(f"Translated {len(bindings)}/{len(results)}",flush=True)
                if errors:
                    raise ExceptionGroup("C++ translation failed",errors)
            except BaseException:
                for future in pending:
                    future.cancel()
                raise
        require_same_inputs(snapshot)
        # Include every checked-in proof. Keeping a second list of names
        # lets a new obligation look verified even if it was never built.
        for proof in sorted((ROOT / "formal").glob("*.v")):
            require(proof.stem not in results, f"module shadowed: {proof.name}")
            shutil.copyfile(proof, out / proof.name)
        sources = sorted(p.name for p in out.glob("*.v"))
        ordered = subprocess.check_output(["rocq", "dep", "-sort", *sources],
                                          text=True, cwd=out).split()
        require(sorted(Path(f).name for f in ordered) == sources, "missing or repeated proof")
        files = [Path(f).stem for f in ordered]
        for index,name in enumerate(files,1):
            if index%25==0 or index==len(files):
                print(f"Rocq {index}/{len(files)}: {name}",flush=True)
            subprocess.run(["rocq", "compile", "-q", name + ".v"], cwd=out, check=True)
        check_isolation(out)
        check_kernel(out, files)
        require_same_inputs(snapshot)
        if __package__:
            from .audit.root import review
        else:
            from audit.root import review
        library=review(ROOT,out,files,options.image,options.audit or options.image/"review")
        require_same_inputs(snapshot)
        print(f"Root coverage verified for {len(library)} modules. Product obligations remain open.",flush=True)
        if options.audit:
            if __package__:
                from .audit.report import publish
            else:
                from audit.report import publish
            publish(out,library,options.audit)
            (options.audit/"bindings.json").write_text(json.dumps(bindings,sort_keys=True,indent=1))
            write_manifest(out, library, list(results)+library[len(files):], snapshot, options.audit)
        if options.compare:
            if __package__:
                from .compare_readers import verify
            else:
                from compare_readers import verify
            verify(out)


if __name__ == "__main__":
    main()
