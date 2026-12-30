"""Project the MayReference bit of Logical::Summary. Qt supplies each
fragment's object flags and units. RankTree's existing model gives
relative subtree counts, independent of original source ordinals.
"""
if __package__:
    from .frames import methods,init,expect,arrow,early,returned
    from .viewport import checked,unique,walk
else:
    from frames import methods,init,expect,arrow,early,returned
    from viewport import checked,unique,walk


def inspect(m):
    summary=m["operator+"]
    expect(init(summary[0],"out"),("*","this"))
    expect(summary[2],("|=","out.any","b.any"))
    returned(summary[-1],"out")
    parts=unique(x for x in m["read"] if x["kind"]=="ForStmt")
    face,ref=parts["inner"][-1]["inner"][3:5]
    expect(init(face,"cf"),("part.charFormat",))
    expect(ref["inner"][0],("||",("cf.isAnchor",),("cf.isImageFormat",)))
    expect(ref["inner"][1],("|=","s.any","MayReference"))
    # An anchor or image need not display a bracket. Unresolved labels
    # and E rows instead supply the source bracket as ordinary text.
    read,chars,result=m["readBlock"]
    expect(init(read,"result"),("read","b",("fields",("b.position",),("+",("b.position",),("b.length",)))))
    expect(chars["inner"][1]["inner"][0]["inner"][-1],("b.text",))
    test,setBit=chars["inner"][-1]["inner"][1]["inner"]
    expect(test,("operator==","ch","91"))
    expect(setBit,("|=","result.any","MayReference"))
    returned(result,"result")
    prune,rank,left,visit,right=m["matching"]
    checked(early(prune,None)==("||",("!",("t.operator bool",)),
            ("!",("&",(arrow("t","total"),"any"),"flags"))),"no eligible row")
    expect(init(rank,"n"),("+","start",("count",arrow("t","left"))))
    expect(left,("matching",arrow("t","left"),"start","flags","visit"))
    expect(visit["inner"][0],("&",(arrow("t","value"),"any"),"flags"))
    expect(visit["inner"][1],("visit","n"))
    expect(right,("matching",arrow("t","right"),("+","n","1"),"flags","visit"))
    frame,report,apply=m["visitReferenceCandidates"]
    checked(early(frame,None)==("||",("||",("!",("this.doc.operator bool",)),
            ("operator!=","this.doc","document")),
            ("!=",(arrow("this.doc","blockCount"),),("count","this.tree"))),"wrong document or block count")
    emit=unique(init(report,"report")["inner"][-1]["inner"])
    expect(emit,("visitBlock",(arrow("this.doc","findBlockByNumber"),"n")))
    expect(apply,("matching","this.tree","0","MayReference","report"))
    return program


def extract_candidates():
    index=methods("editor/blocksummary.h","Logical::BlockSummary",
                  {"visitReferenceCandidates":2,"matching":4,"readBlock":1})
    index.update(methods("editor/blocksummary.h","Logical::Summary",{"read":2,"operator+":1}))
    return inspect(index)


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender FenceLookup RankProgram ReferenceProgram.
Fixpoint objectBit (parts:list (bool*bool)) :=
  match parts with []=>false | (link,image)::rest=>orb (orb link image) (objectBit rest) end.
Definition eligible text parts := orb (objectBit parts) (containsOpen text).
Fixpoint matching t start : list nat :=
  match t with
  | Leaf=>[]
  | Node l _ b r=>
    if possible t then
      let n:=start+nodes l in
      matching l start ++ (if b then [n] else []) ++ matching r (n+1)
    else []
  end.
Definition dispatch live same count t :=
  if andb (andb live same) (Nat.eqb count (nodes t)) then matching t 0 else [].
"""
