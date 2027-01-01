"""Lower code owners and the writer/reader of a range inside a cell.
Table, cell, owner, marker and language identities are exact Qt observations.
No identity is derived from the payload text."""
if __package__:
    from .frames import init,expect,early,returned,checked,expr,strip
    from .viewport import editor_declaration,unique,walk
else:
    from frames import init,expect,early,returned,checked,expr,strip
    from viewport import editor_declaration,unique,walk


def extract_code_group():
    m={}
    for name in ('sameCodeBlock','codeCellRange','takeCellCode','codeCellSource'):
        m[name]=editor_declaration('../document/markdown.h','Markdown::'+name,'FunctionDecl',name,
                                   definition=True)['inner'][-1]['inner']
    m['read']=editor_declaration('../document/markdownreader.cpp','Markdown::read','FunctionDecl','read',
                                 definition=True)['inner'][-1]['inner']
    m["writeTable"]=editor_declaration('../document/markdowntable.h','Markdown::writeTable',
                         'FunctionTemplateDecl','writeTable')['inner'][-1]['inner'][-1]['inner']
    return lower(m)


def lower(m):
    guard,formats,owner,table,cell=m["sameCodeBlock"]
    checked(early(guard,False)==("||",("!",("code","a")),("!",("code","b"))),"only code")
    mismatch=lambda f,k:("operator!=",("left."+f,k),("right."+f,k))
    checked(early(owner,False)==("||",("||",mismatch("property","FenceOwner"),
            mismatch("stringProperty","BlockCodeFence")),mismatch("stringProperty","BlockCodeLanguage")),"same owner")
    current=lambda b:((("construct","QTextCursor",b),"currentTable"),)
    expect(init(table,"table"),current("a"))
    returned(cell,("&&",("==","table",current("b")),("||",("!","table"),
        ("operator==",("table.cellAt",("a.position",)),("table.cellAt",("b.position",))))))
    first,loop,ret=m["takeCellCode"]
    expect(init(first,"first"),"cursor")
    expect(loop["inner"][0],("&&",("operator!=","cursor","last"),("sameCodeBlock","first",("cursor.next",))))
    expect(loop["inner"][1],("operator=","cursor",("cursor.next",)))
    returned(ret,("codeCellRange","first","cursor"))
    returned(m["codeCellSource"][0],("codeCellRange",((("cell.firstCursorPosition",),"block"),),
                                      ((("cell.lastCursorPosition",),"block"),)))
    f=m["codeCellRange"][1]["inner"]
    expect(init(f[0],"line"),"b")
    expect(f[2],("line.isValid",))
    expect(f[3],("operator=","line",("line.next",)))
    fail,take,done=f[4]["inner"]
    checked(early(fail,("defaultValue","QString"))==("!",("sameCodeBlock","b","line")),"only one owner")
    expect(take,("operator<<","lines",("line.text",)))
    expect(done["inner"][0],("operator==","line","last"))
    checked(done["inner"][1]["kind"]=="BreakStmt","stop at cell boundary")
    cells=m["writeTable"][4]["inner"][-1]["inner"][3]["inner"][-1]["inner"]
    blocks=cells[6]["inner"][-1]["inner"]
    expect(blocks[1]["inner"][0],("code","block"))
    expect(blocks[1]["inner"][1]["inner"][0],("operator+=","field",("takeCellCode","block","last")))
    checked(blocks[1]["inner"][1]["inner"][1]["kind"]=="ContinueStmt","one spelling")
    expect(blocks[3],("append","field","block",("render","block",("alignment.at","col")),True))
    expect(cells[7],("finish","field","first"))
    read=unique(x for x in m["read"] if any(n.get("name")=="applyFenceCss" or
         n.get("referencedDecl",{}).get("name")=="applyFenceCss" for n in walk(x)))
    b=read["inner"][1]["inner"][-1]["inner"][-1]["inner"]
    expect(init(b[3],"text"),("decodeEntities","m.body"))
    expect(init(b[6],"at"),("m.language.indexOf","style","default","default"))
    expect(init(b[7],"lang"),("if",("<","at","0"),"m.language",("m.language.left","at")))
    expect(unique(n for n in walk(b[8]) if n.get("kind")=="CallExpr" and
         any(v.get("referencedDecl",{}).get("name")=="decodeEntities" for v in walk(n["inner"][0]))),
         ("decodeEntities","lang"))
    expect(b[12]["inner"][0],(">=","at","0"))
    expect(b[12]["inner"][1],("applyFenceCss","cf",("decodeEntities",
          ((("construct","QStringView","m.language"),"sliced"),("+","at",("style.size",))))))
    expect(b[14],("c.insertText","text","cf"))
    return program


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender SourceLex.
Record Key:=key { serial:nat; fence:nat; language:Text; table:option (nat*nat) }.
Record Block:=block { identity:option Key; payload:Text }.
Definition sameCell x y:=match x,y with
 | None,None=>true | Some (t,c),Some (u,d)=>andb (Nat.eqb t u) (Nat.eqb c d) | _,_=>false end.
Definition matches a b:=match identity a,identity b with
 | Some p,Some q=>andb (andb (andb (Nat.eqb (serial p) (serial q))
          (Nat.eqb (fence p) (fence q))) (same (language p) (language q))) (sameCell (table p) (table q))
 | _,_=>false end.
Fixpoint advance first xs:=
 match xs with []=>([],[]) | h::t=>if matches first h then
 let '(ls,r):=advance first t in (h::ls,r)
 else ([],xs) end.
Fixpoint sections fuel xs:=match fuel,xs with
 | 0,_|_,[]=>[]
 | S k,f::rest=>let '(same,tail):=advance f rest in (f::same)::sections k tail end.
"""
