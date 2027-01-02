"""Extract one suffix grammar for the historical readers and Edit.
The JSON decoder validates array membership, never its field spelling.
"""
import json
if __package__:
    from .frames import methods, init, expect, returned, early, checked, arrow
    from .viewport import editor_declaration, unique, walk
else:
    from frames import methods, init, expect, returned, early, checked, arrow
    from viewport import editor_declaration, unique, walk


def extract_legacy_footer():
    m=methods("document/legacyfooter.h","SourceFormat::LegacyFooter",dict(locate=2,find=1,array=1,token=1))
    for source,qualified,kind in [("edit.cpp","SourceEdit::Edit::reconcileOwners","CXXMethodDecl"),
            ("formula.h","Formula::inlineStyles","FunctionDecl"),("markdownreader.cpp","Markdown::read","FunctionDecl")]:
        name=qualified.split("::")[-1]
        m[name]=editor_declaration("../document/"+source,qualified,kind,name,definition=True)["inner"][-1]["inner"]
    return lower(m)


def lower(m):
    a,b,c,math,end,final,space,missing,head,line,payload,at,reject,first,body,split,out=m["locate"]
    def literal(node):
        return json.loads(unique(n["value"] for n in walk(node) if n.get("kind")=="StringLiteral").removeprefix("u"))
    opening,table,suffix=map(literal,(a,b,c))
    checked(opening.endswith("[") and table.endswith("[") and suffix=="]-->","array envelope")
    expect(init(math,"math"),("==","kind","Formulas"))
    expect(init(end,"end"),("text.size",))
    def prior(x):
        return ("operator[]","text",("-",x,"1"))
    def dec(node,x):
        expect(node,("--",x))
    def optional_cr(n,x):
        expect(n["inner"][0],("&&",x,("operator==",prior(x),"13")))
        dec(n["inner"][1],x)
    expect(final["inner"][0],("&&",("&&","math","end"),("operator==",prior("end"),"10")))
    lf,cr=final["inner"][1]["inner"]
    dec(lf,"end")
    optional_cr(cr,"end")
    expect(space["inner"][0],"end")
    unit,stop,step=space["inner"][1]["inner"]
    expect(init(unit,"c"),((prior("end"),"unicode"),))
    expect(stop["inner"][0],("&&",("&&",("!=","c","32"),("!=","c","9")),
                     ("||",("||","math",("<","c","10")),(">","c","13"))))
    checked(stop["inner"][1]["kind"]=="BreakStmt","stop at non-padding")
    dec(step,"end")
    null=("defaultValue","std::optional<LegacyFooter>")
    prefix=("text.first","end")
    checked(early(missing,null)==("!",((prefix,"endsWith"),"suffix","default")),"right edge")
    expect(init(head,"head"),("if","math","formula","table"))
    expect(init(line,"line"),("+",((prefix,"lastIndexOf"),"10","default"),"1"))
    expect(init(payload,"payload"),("text.sliced","line",("-",("-","end","line"),("suffix.size",))))
    expect(init(at,"at"),("payload.indexOf","head","default","default"))
    checked(early(reject,null)==("||",("<","at","0"),("&&","math",
            ("||",("||",("!","line"),"at"),("payload.contains","13","default")))),"formula anchors its own line")
    expect(init(first,"first"),("+","line","at"))
    expect(init(body,"body"),"first")
    condition,form,grid=split["inner"]
    expect(condition,"math")
    lf,cr=form["inner"]
    dec(lf,"body")
    optional_cr(cr,"body")
    gate,reduce=unique(grid["inner"])["inner"]
    expect(gate,("&&","body",("operator==",prior("body"),"10")))
    dec(reduce,"body")
    returned(out,("construct","LegacyFooter",("fields","kind","body","first",
             ("-",("+","first",("head.size",)),"1"),("+",("-","end",("suffix.size",)),"1"),"end")))
    for name,start,past in [("array","arrayFirst","arrayPast"),("token","first","past")]:
        returned(unique(m[name]),("text.sliced","this."+start,("-","this."+past,"this."+start)))
    first,rest=m["find"]
    expect(init(first["inner"][0],"math"),("locate","text","Formulas"))
    expect(first["inner"][1],("math.operator bool",))
    returned(first["inner"][2],"math")
    returned(rest,("locate","text","Tables"))
    consumers(m)
    flush(m["reconcileOwners"])
    def units(s):
        return "".join(str(ord(k))+"::" for k in s)+"[]"
    return program.replace("@MATH@",units(opening)).replace("@TABLE@",units(table)).replace("@END@",units(suffix))


def consumers(m):
    def read(key):
        return arrow("footer",key)
    def decode(text):
        return ("fromJson",(((read("array"),text),"toUtf8"),),"default")
    math=m["inlineStyles"]
    expect(init(math[1],"footer"),("locate","text","Formulas"))
    checked(early(math[2],"text")==("!",("footer.operator bool",)),"absent formula footer")
    expect(init(math[3],"data"),decode("text"))
    checked(early(math[4],"text")==("!",("data.isArray",)),"invalid formula footer")
    expect(init(math[7],"body"),("text.left",read("bodyEnd")))
    opening,gate,body=m["read"][5]["inner"]
    expect(init(opening,"footer"),("locate","source","Tables"))
    expect(gate,("footer.operator bool",))
    data,valid=body["inner"]
    expect(init(data,"data"),decode("source"))
    expect(valid["inner"][0],("data.isArray",))
    sizes,truncate=valid["inner"][1]["inner"]
    expect(sizes,("operator=","sizes",("data.array",)))
    expect(truncate,("source.truncate",read("bodyEnd")))
    edit=m["reconcileOwners"]
    expect(init(edit[1],"footer"),("find","text"))
    checked(early(edit[2],"text")==("!",("footer.operator bool",)),"missing annotation")
    expect(init(edit[3],"original"),("original","this.applied",read("first"),("-",read("past"),read("first"))))
    checked(early(edit[4],"text")==("<","original","0"),"whole token survived")
    expect(init(edit[5],"prior"),("locate",("this.read",),read("kind")))
    checked(early(edit[6],"text")==("||",("||",("!",("prior.operator bool",)),("!=",arrow("prior","first"),"original")),
           ("operator!=",(arrow("prior","token"),("this.read",)),(read("token"),"text"))),"prior reader agreement")
    expect(init(edit[9],"before"),("operator()","starts",((("this.read",),"left"),arrow("prior","bodyEnd"))))
    expect(init(edit[10],"records"),("fields",(read("array"),"text"),("before.size",)))
    checked(early(edit[11],"text")==("records.isEmpty",),"validated arity")
    expect(init(edit[12],"after"),("operator()","starts",("text.left",read("bodyEnd"))))


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations SourceLex InlineProgram.
Definition header math : Text := if math:bool then @MATH@ else @TABLE@.
Definition suffix:Text:=@END@.
Definition ws math c:=orb (orb (Nat.eqb c 32) (Nat.eqb c 9))
 (andb (negb math) (andb (Nat.leb 10 c) (Nat.leb c 13))).
Definition cr (s:Text):=match s with c::t=>if Nat.eqb c 13 then t else s|_=>s end.
Definition stripEnd math s :=
 let r:=reverseText s in
 let t:=match r with c::t=>if andb math (Nat.eqb c 10) then cr t else r|_=>r end in
 reverseText (dropWhile (ws math) t).
Fixpoint rowStart s i:=match s with
 | []=>0 |c::t=>let n:=rowStart t (S i) in
   if Nat.eqb n 0 then (if Nat.eqb c 10 then S i else 0) else n end.
Definition edge math pre:=reverseText
 (if math:bool then cr (skipn 1 (reverseText pre)) else dropWhile (Nat.eqb 10) (reverseText pre)).
Record Footer:=note { maths:bool; body:Text; left:Text; token:Text; records:Text; tail:Text }.
Definition locate math s:option Footer:=
 let core:=stripEnd math s in let n:=length core in let line:=rowStart core 0 in
 let last:=n-length suffix in
 let payload:=selected core line (last-line) in
 if Operations.same (skipn last core) suffix then
 match findText (header math) payload with
 | None=>None
 | Some pos=>if andb math (orb (orb (Nat.eqb line 0) (negb (Nat.eqb pos 0))) (any (Nat.eqb 13) payload))
   then None else
   let a:=line+pos in let pre:=firstn a core in let from:=a+length (header math)-1 in
   Some (note math (edge math pre) pre (skipn a core)
          (selected core from (S last-from)) (skipn n s)) end
 else None.
Definition find s:=match locate true s with Some f=>Some f|None=>locate false s end.
Definition proposal (original:nat->nat->option nat) old now :=
 match find now with
 | Some f=>match original (length (left f)) (length (token f)),locate (maths f) old with
   | Some i,Some g=>
     if andb (Nat.eqb (length (left g)) i) (Operations.same (token g) (token f))
     then Some (g,f) else None
   | _,_=>None end
 | _=>None end.
"""


def flush(edit):
    check,erase,repair=edit[17]["inner"]
    expect(check,("after.isEmpty",))
    point=lambda name:arrow("footer",name)
    checked(early(unique(erase["inner"]),"text")==("!",("writer.append",("fields",point("first"),point("past")),
             ("defaultValue","const QString"))),"only the comment is removed")
    base,start,_,writer,initial,loop,end=repair["inner"]
    expect(init(base,"base"),("construct","int",point("arrayFirst")))
    expect(init(start,"copied"),("+","base","1"))
    run=unique(n for n in walk(writer) if n.get("kind")=="LambdaExpr")
    old,put,clean,done=run["inner"][-1]["inner"]
    checked(early(old,False)==("<","end","copied"),"copy order")
    value=((("construct","QStringView","text"),"sliced"),"copied",("-","end","copied"))
    checked(early(put,False)==("&&",("operator!=",value,"pending"),
            ("!",("writer.append",("fields","copied","end"),"pending"))),"one admitted gap")
    expect(clean,("pending.clear",))
    returned(done,True)
    expect(init(initial,"first"),True)
    expect(loop["inner"][1]["inner"][0]["inner"][-1],"after")
    comma,mark,prior,branch=loop["inner"][-1]["inner"]
    expect(comma["inner"][0],("!","first"))
    expect(comma["inner"][1],("operator+=","pending","44"))
    expect(mark,("=","first",False))
    empty=("construct","Grant",("fields",("-","1"),("-","1")))
    expect(init(prior,"field"),("inherit","before","records","this.applied","pos",empty))
    gate,new,kept=branch["inner"]
    expect(gate,("<","field.first","0"))
    checked([n["value"] for n in walk(new) if n.get("kind")=="StringLiteral"]==['u"null"'],
            "new object has no positional metadata")
    issue,advance=kept["inner"]
    checked(early(issue,"text")==("!",("operator()","flush",("+","base","field.first"))),"left edge")
    expect(advance,("=","copied",("+","base","field.last")))
    checked(early(end,"text")==("!",("operator()","flush",("-",point("arrayPast"),"1"))),"right edge")
    checked(early(edit[18],"text")==("written.isEmpty",),"unchanged output")
    expect(init(edit[19],"result"),((("move","output"),"commit"),))
    checked(early(edit[20],"text")==("!",("result.operator bool",)),"rollback")
    expect(edit[21],("operator=","this.spelling",("move","updated")))
    returned(edit[22],("move",("operator*","result")))


program+="""
Require Fields Lineage Pieces.
(* Pending text is committed only between retained fields. Absolute
   offsets in the original input start at the opening array bracket. *)
Fixpoint offset items i:=match (items:list Text),i with
 | v::t,S n=>length v+1+offset t n | _,_=>1 end.
Definition separator first:=if first:bool then [] else [44].
Definition link positions items plan cap j:=Lineage.ownerAt positions (length (items:list Text))
 (Lineage.ownership (Reload.instructions 0 0 plan) j 1 cap).
Fixpoint pending items ranks first copied acc :option Text:=
 match ranks with
 | []=>if Nat.leb copied (S (length (Fields.encode items))) then Some acc else None
 | rank::t=>let next:=acc++separator first in
   match rank with
   | None=>pending items t false copied (next++Fields.absent)
   | Some i=>let a:=offset items i in let v:=Fields.lookup items i in
     if andb (Nat.ltb i (length items)) (Nat.leb copied a) then
       option_map (fun rest=>next++v++rest) (pending items t false (a+length v) [])
     else None end end.
Definition reflow pos items plan cap after :=
 pending items (map (link pos items plan cap) after) true 1 [].
"""

# The same imported flush loop with its leading retained units kept in
# the plan. Coordinates here begin at the array's opening bracket. No
# further gaps can be made inside a surviving lexical item.
program+="""
Require IndexedRows.
Definition prefixPlan lead p :=
 match p with
 | Tail rest=>Tail (lead++rest)
 | Change k d v t=>Change (lead++k) d v t end.
Definition flushGap lead old fresh t :=
 if IndexedRows.sameText old fresh then prefixPlan (lead++old) t else Change lead old fresh t.
Fixpoint fieldPlan items ranks first copied acc lead trailing : option Plan :=
 let source:=91::Fields.encode items in
 match ranks with
 | []=>if Nat.leb copied (length source) then
        Some (flushGap lead (skipn copied source) acc (Tail trailing)) else None
 | rank::t=>
    let next:=acc++separator first in
    match rank with
    | None=>fieldPlan items t false copied (next++Fields.absent) lead trailing
    | Some i=>let a:=offset items i in let v:=Fields.lookup items i in
       if andb (Nat.ltb i (length items)) (Nat.leb copied a) then
         option_map (flushGap lead (selected source copied (a-copied)) next)
            (fieldPlan items t false (a+length v) [] v trailing)
       else None
    end
 end.
"""
