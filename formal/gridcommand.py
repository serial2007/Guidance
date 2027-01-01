"""Lower the seven structural actions and WritingPage's shared removal path.

The input rectangle is the one returned by Qt for the captured cursor.
The model describes coordinates issued to the table, not how QTextTable
allocates or stores its cells. Preserve the directional undo endpoints.
"""
import ast
if __package__:
    from .frames import init, expect, early, returned, methods
    from .viewport import checked, editor_declaration, unique, strip, walk, expr, lower
else:
    from frames import init, expect, early, returned, methods
    from viewport import checked, editor_declaration, unique, strip, walk, expr, lower


def method(path, cls, name):
    d = editor_declaration(path, cls+"::"+name, "CXXMethodDecl", name)
    return unique(n for n in d["inner"] if n["kind"] == "CompoundStmt")["inner"]


def toolbar(body):
    # Action names assign the public meaning of i; do not infer the
    # intended side of an insertion from a subsequently observed result.
    rows = unique(n for n in body if n["kind"] == "ForStmt" and
                  expr(n["inner"][2]) == ("<", "i", ("actions.size",)))
    preceding = body.index(rows)
    labels = [ast.literal_eval('b'+x["value"]).decode("utf-8")
              for x in walk(body[preceding-1]) if x["kind"] == "StringLiteral"]
    checked(labels == ["上方插行","下方插行","左侧插列","右侧插列","删行","删列","删除表格"],
            "grid action order")
    issued = unique(n for n in walk(body[preceding-2]) if n["kind"] == "LambdaExpr")
    expect(unique(issued["inner"][-1]["inner"]), ("this.beginTableCommand","table","rows","at","count"))
    start, _, _, step, add = rows["inner"]
    expect(init(start,"i"),"0")
    expect(step, ("++","i"))
    fun, icon, name, editor, closure = strip(add)["inner"]
    expect(fun, "this.tableTools.addAction")
    expect(icon, ("tableIcon","i"))
    expect(name, ("operator[]","actions","i"))
    expect(editor, "this")
    cb = unique(n for n in walk(closure) if n.get("kind")=="LambdaExpr")
    checked(list(map(expr,cb["inner"][1:-1])) == ["this","i"], "capture index by value")
    capture, delete, point, table, guard, cell, begin, sizes, pad, insert, layout, end, *rest = cb["inner"][-1]["inner"]
    blocked=lower(early(capture,None),{"this.loading":"loading",("this.inSource",):"sourceMode",
                                      ("this.page.isReadOnly",):"locked"})
    test, removal = delete["inner"]
    expect(test, (">=","i","4"))
    expect(removal["inner"][1], ("this.page.removeTablePart",
           ("if",("==","i","4"),"Rows",("if",("==","i","5"),"Columns","Table"))))
    returned(removal["inner"][-1], None)
    expect(init(point,"c"), ("this.page.textCursor",))
    expect(init(table,"t"), ("c.currentTable",))
    checked(early(guard,None)==("!","t"), "detached grid")
    expect(init(cell,"cell"), ("t.cellAt","c"))
    expect(begin, ("c.beginEditBlock",))
    expect(init(sizes,"widths"), ("baseWidths","t"))
    expect(init(pad,"padding"), ("basePadding","t"))
    row, above, left = insert["inner"]
    expect(row, ("<","i","2"))
    align, at, note, apply, styles = above["inner"]
    expect(init(align,"alignments"), ("columnAlignment","t"))
    expect(init(at,"row"), ("+",("cell.row",),"i"))
    expect(note, ("this.beginTableCommand","t",True,"row","1"))
    expect(apply, ("t.insertRows","row","1"))
    expect(styles["inner"][-1]["inner"][-1],
           ((((("t.cellAt","row","col"),"firstCursorPosition"),),"mergeBlockFormat"),"block"))
    at, width, note, apply, styles = left["inner"]
    column = ("+",("cell.column",),("-","i","2"))
    expect(width["inner"][0], ("==",("widths.size",),("t.columns",)))
    expect(width["inner"][1], ("widths.insert","column",("widths.value",("cell.column",))))
    expect(init(at,"column"), column)
    expect(note, ("this.beginTableCommand","t",False,"column","1"))
    expect(apply, ("t.insertColumns","column","1"))
    writes = styles["inner"][1]["inner"][-1]["inner"][-1]["inner"]
    expect(init(writes[0],"inserted"), ("t.cellAt","row","column"))
    expect(writes[1]["inner"][1], ((("inserted.firstCursorPosition",),"mergeBlockFormat"),"left"))
    expect(layout, ("layoutTable","t","widths","padding","default"))
    expect(end, ("c.endEditBlock",))
    return len(labels),blocked


def removal(body):
    (point, grid, guard, cell, default, capture, validate, choose, decide, remember,
     extent, start, last, bind, endpoints, clear, begin, apply, end, undo, show, _, _, done) = body
    expect(init(point,"c"), ("this.textCursor",))
    expect(init(grid,"table"), ("c.currentTable",))
    reject = lower(early(guard,False), {"table":"attached",("this.isReadOnly",):"locked"})
    expect(init(cell,"cell"),("table.cellAt","c"))
    checked([(i["name"],expr(unique(i["inner"]))) for i in default["inner"]]==
            [("row",("cell.row",)),("col",("cell.column",)),("rows","1"),("cols","1")],
            "one cell without rectangle")
    select = ("c.hasComplexSelection",)
    expect(capture["inner"][0],select)
    expect(capture["inner"][1],("c.selectedTableCells",("&","row"),("&","rows"),("&","col"),("&","cols")))
    checked(early(validate,False)==("||",("!",("axis","row","rows",("table.rows",))),
            ("!",("axis","col","cols",("table.columns",)))),"validate before structural selection")
    expect(choose["inner"][0], ("==","target","Selection"))
    skip, fallback = choose["inner"][1]["inner"]
    checked(early(skip,False)==("!",select), "a text selection is not structural")
    fullRows = ("==","rows",("table.rows",))
    fullCols = ("==","cols",("table.columns",))
    test, horizontal, alt = fallback["inner"]
    expect(test,fullCols)
    expect(horizontal,("=","target","Rows"))
    height, vertical, no = alt["inner"]
    expect(height,fullRows)
    expect(vertical,("=","target","Columns"))
    returned(no,False)
    whole = lower(expr(init(decide,"whole")), {("==","target","Table"):"all",
        ("==","target","Rows"):"byRow", ("==","target","Columns"):"byCol",
        fullRows:"fullRows", fullCols:"fullCols"})
    expect(remember["inner"][0],("&&",("!","whole"),("this.beforeTableResize.operator bool",)))
    isrow = ("==","target","Rows")
    expect(remember["inner"][1],("operator()","this.beforeTableResize","table",isrow,
           ("if",isrow,"row","col"),("if",isrow,("-","rows"),("-","cols"))))
    expect(init(extent,"extent"), ("this.document",))
    first = ("-",("table.firstPosition",),"1")
    expect(start,("extent.setPosition",first,"default"))
    expect(last,("extent.setPosition",("+",("table.lastPosition",),"1"),"KeepAnchor"))
    expect(init(bind,"tableIntent"),("this.inputRange.bind","extent","default"))
    checked([(d["name"],expr(unique(d["inner"]))) for d in endpoints["inner"]] ==
            [("anchor",("c.anchor",)),("position",("c.position",))],"save endpoints before removal")
    expect(clear, ("c.clearSelection",))
    expect(begin, ("c.beginEditBlock",))
    test, all_cells, part = apply["inner"]
    expect(test, "whole")
    expect(all_cells["inner"][0], ("c.setPosition",first,"default"))
    expect(all_cells["inner"][1], ("table.removeRows","0",("table.rows",)))
    branch, caret = part["inner"]
    test, rows, cols = branch["inner"]
    expect(test, ("==","target","Rows"))
    expect(unique(rows["inner"]), ("table.removeRows","row","rows"))
    _, _, width, remove, layout = cols["inner"]
    expect(width["inner"][0], ("==",("widths.size",),("table.columns",)))
    expect(width["inner"][1], ("widths.remove","col","cols"))
    expect(remove, ("table.removeColumns","col","cols"))
    expect(layout, ("layoutTable","table","widths","padding","default"))
    slot = ("table.cellAt",("qMin","row",("-",("table.rows",),"1")),
            ("qMin","col",("-",("table.columns",),"1")))
    expect(caret, ("c.setPosition",((((slot,"firstCursorPosition"),),"position"),),"default"))
    expect(end, ("c.endEditBlock",))
    expect(undo, ("this.history.setUndoSelection","anchor","position","default"))
    expect(show, ("this.setTextCursor","c"))
    returned(done, True)
    return reject,whole


def program(entry, reject, whole):
    size,blocked=entry
    return f"""From Corelib Require Import Lists.ListDef.
Require Import EditRender.
Inductive Removal := Selection | Rows | Columns | Table.
Inductive Command := Keep | AddRow (i:nat) | AddCol (i:nat)
   | CutRows (i k:nat) | CutCols (i k:nat) | ClearGrid.
Record Rect := rect {{ top:nat; height:nat; left:nat; width:nat }}.
Definition effective (complex:bool) r c bounds := if complex then bounds else rect r 1 c 1.
Definition wholeGrid (all byRow byCol fullRows fullCols:bool) := {whole}.
Definition removePart (attached locked complex:bool) target R C bounds :=
  if {reject} then Keep else
  let fullRows:=Nat.eqb (height bounds) R in
  let fullCols:=Nat.eqb (width bounds) C in
  let action:=match target with
    | Selection=>if complex then
        if fullCols then Rows else if fullRows then Columns else Selection
      else Selection
    | other=>other end in
  match action with
  | Selection=>Keep
  | Rows=>if wholeGrid false true false fullRows fullCols then ClearGrid
          else CutRows (top bounds) (height bounds)
  | Columns=>if wholeGrid false false true fullRows fullCols then ClearGrid
             else CutCols (left bounds) (width bounds)
  | Table=>if wholeGrid true false false fullRows fullCols then ClearGrid else Keep
  end.
Require CellSelectionKernel.
Definition validGrid R C b := andb (CellSelectionKernel.axis (top b) (height b) R)
 (CellSelectionKernel.axis (left b) (width b) C).
Definition checkedRemoval attached locked complex target R C b :=
 if validGrid R C b then removePart attached locked complex target R C b else Keep.
Definition press i (loading sourceMode attached locked complex:bool) R C r c selection :=
  if {blocked} then Keep else
  if Nat.ltb i {size} then
    if Nat.leb 4 i then
      checkedRemoval attached locked complex (if Nat.eqb i 4 then Rows else
        if Nat.eqb i 5 then Columns else Table) R C (effective complex r c selection)
    else if attached then if Nat.ltb i 2 then AddRow (r+i) else AddCol (c+(i-2))
         else Keep
  else Keep.
Definition afterDelete first remaining := Nat.min first (remaining-1).
"""


def projection(m):
    # -1 is None. An ordinal identifies a retained occurrence, including
    # empty and repeated fields. A shape check cannot issue that identity.
    direct, walkAxis, ok = m["identity"]
    checked(early(direct, False)==("!=",("axis.size",),"extent"), "original extent")
    for loop, bound in ((walkAxis,"extent"),(m["original"][2],"count")):
        begin, _, limit, step, body = loop["inner"]
        expect(init(begin,"i"),"0")
        expect(limit,("<","i",bound))
        expect(step,("++","i"))
    expect(body,("owners.append","i"))
    returned(m["original"][-1],"owners")
    checked(early(walkAxis["inner"][-1], False)==("!=",("axis.at","i"),"i"), "same owner at every position")
    returned(ok,True)
    axis, guard, edit = m["resize"]
    expect(init(axis,"axis"), ("if","vertical","this.rows","this.columns"))
    expect(guard["inner"][0],("||",("||",("||",("||",("!",("this.fits","height","width")),
           ("<","at","0")),(">","at",("axis.size",))),("<","count",("-","at",("axis.size",)))),("!","count")))
    first, second, stop = guard["inner"][1]["inner"]
    expect(first,("this.rows.clear",))
    expect(second,("this.columns.clear",))
    returned(stop,None)
    test, insert, delete = edit["inner"]
    expect(test,(">","count","0"))
    expect(insert,("axis.insert","at","count",("-","1")))
    expect(delete,("axis.remove","at",("-","count")))
    returned(unique(m["physical"]),("if",(">","row","0"),("+","row","1"),"row"))
    p=m["project"]
    expect(init(p[2],"sameColumns"),("identity","this.columns","oldWidth"))
    row=p[10]["inner"][-1]["inner"]
    expect(init(row[2],"old"), ("if",("==","i","1"),"1",("physical",("this.rows.at",
           ("if",("==","i","0"),"0",("-","i","1"))))))
    expect(init(row[5],"raw"),("source.at","old"))
    expect(init(row[6],"previous"),("prior.at","old"))
    expect(row[8]["inner"][0], ("&&","sameColumns",("operator==","previous","line")))
    fields=row[16]["inner"][-1]["inner"]
    expect(init(fields[3],"from"),("this.columns.at","col"))
    expect(fields[5]["inner"][0],(">=","from","0"))
    valid=fields[5]["inner"][1]["inner"]
    expect(valid[0]["inner"][0]["inner"][0],("was.at","from"))
    expect(valid[2],("trimCellPadding","previous","p","q"))
    expect(valid[3],("trimCellPadding","line","r","s"))
    same, retain = valid[4]["inner"]
    expect(same,("operator==",((("construct","QStringView","previous"),"sliced"),"p",("-","q","p")),
           ((("construct","QStringView","line"),"sliced"),"r",("-","s","r"))))
    expect(retain["inner"][0]["inner"][0]["inner"][0],("originalFields.at","from"))
    expect(retain["inner"][1],("keep",("+","start","left"),("+","start","right")))
    checked(retain["inner"][2]["kind"]=="ContinueStmt","retained field ends this iteration")
    expect(fields[-1],("operator+=","pending","value"))
    return """
Fixpoint ownersFrom i n : list (option nat) :=
  match n with 0=>[] | S k=>Some i::ownersFrom (S i) k end.
Fixpoint identicalFrom i (axis:list (option nat)) :=
  match axis with
  | []=>true
  | None::_=>false
  | Some old::xs=>andb (Nat.eqb old i) (identicalFrom (S i) xs)
  end.
Definition reuseEntire extent axis equalText :=
  andb (andb (Nat.eqb (length axis) extent) (identicalFrom 0 axis)) equalText.
Definition priorField (owner:option nat) (same:bool) :=
  match owner with Some n=>if same then Some n else None | None=>None end.
"""


def extract_grid_command():
    return program(toolbar(method("editor.h","Editor","extraTools")),
                   *removal(method("writingpage.h","WritingPage","removeTablePart"))) + projection(
        methods("editor/tableprojection.h","Logical::TableProjection",{
            "project":5,"resize":5,"identity":2,"original":1,"physical":1}))
