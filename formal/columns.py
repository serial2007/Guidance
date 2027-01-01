"""Project documentCursorMap's text lanes. The diff is only a candidate.
The two-frontier checks are shared with PieceText::applyChanges."""
if __package__:
    from .frames import methods,init,expect,returned,early,arrow
    from .viewport import checked,expr,strip,unique,walk
else:
    from frames import methods,init,expect,returned,early,arrow
    from viewport import checked,expr,strip,unique,walk


def extract_columns():
    m=methods("document/columnbinding.h","SourceFormat::ColumnBinding",dict(assign=6))
    m.update(methods("editor/editor.h","Editor",dict(documentCursorMap=0)))
    return lower(m)


def lower(m):
    proposal,empty,verify,begin,copy,emit,tail=m["assign"]
    expect(init(proposal,"changes"),("changes","lexical","visible"))
    expect(init(empty,"ambiguous"),("defaultValue","QSet<QChar>"))
    fail,stop=verify["inner"]
    checked(fail.get("opcode")=="!","validate before issuing columns")
    visit,left,right,changes,fn=strip(unique(fail["inner"]))["inner"]
    checked(list(map(expr,(visit,left,right,changes)))==["visitChanges","lexical","visible","changes"],"whole diff")
    a,b,done=strip(fn)["inner"][-1]["inner"]
    for node,src in [(a,("lexical.sliced","c.before","c.removed")),(b,"added")]:
        expect(node["inner"][1]["inner"][0]["inner"][-1],src)
        expect(node["inner"][-1],("ambiguous.insert","ch"))
    returned(done,True)
    returned(stop,None)
    checked([(v["name"],expr(v["inner"][0])) for v in begin["inner"]]==[("x","0"),("y","0")],"initial frontier")
    setup,l,r,loop=init(copy,"retain")["inner"][-1]["inner"]
    checked([(v["name"],expr(v["inner"][0])) for v in setup["inner"]]==[("a","x"),("z","past")],"retained island")
    expect(l["inner"][0],("||","x","y"))
    expect(r["inner"][0],("!","last"))
    for node,index,step in [(l,"a",("++","a")),(r,("-","z","1"),("--","z"))]:
        gate,bump=node["inner"][1]["inner"]
        expect(gate,("&&",("<","a","z"),("ambiguous.contains",("operator[]","lexical",index))))
        expect(bump,step)
    start,_,limit,inc,body=loop["inner"]
    expect(init(start,"k"),"a")
    expect(limit,("<","k","z"))
    expect(inc,("++","k"))
    char,column,issue=body["inner"]
    expect(init(char,"c"),("operator[]","lexical","k"))
    expect(init(column,"j"),("+","y",("-","k","x")))
    expect(issue["inner"][0],("transfer",("operator==","c",("operator[]","visible","j")),
                             ("operator==","c","ObjectReplacementCharacter")))
    expect(issue["inner"][1],("=",("operator[]","out",("+","destination","j")),("original.at",("+","source","k"))))
    expect(emit["inner"][1]["inner"][0]["inner"][-1],"changes")
    keep,x,y=emit["inner"][-1]["inner"]
    expect(keep,("operator()","retain","c.before",False))
    expect(x,("=","x",("+","c.before","c.removed")))
    expect(y,("=","y",("+","c.after","c.added")))
    expect(tail,("operator()","retain",("construct","int",("lexical.size",)),True))
    doc=m["documentCursorMap"]
    raw,body,assign=init(doc[5],"textRun")["inner"][-1]["inner"]
    for node,name,src,start,end in [(raw,"a","base.plain","from","end"),(body,"b","out.plain","dest","stop")]:
        expect(init(node,name),((("construct","QStringView",src),"sliced"),start,("-",end,start)))
    expect(assign,("assign","a","b","base.sourceStart","out.sourceStart","from","dest"))
    at,unmapped,lookup,missing,end,available,decide=doc[11]["inner"][-1]["inner"]
    expect(init(at,"at"),("operator[]","out.sourceStart","i"))
    expect(unmapped["inner"][0],("||",(">=","at","0"),("operator!=",("out.plain.at","i"),"10")))
    expect(init(lookup,"line"),("this.bodyOwners.lineAt","i"))
    expect(missing["inner"][0],("!",("line.operator bool",)))
    checked(all(n["inner"][1]["kind"]=="ContinueStmt" for n in (unmapped,missing)),"only real mapped rows")
    expect(init(end,"end"),(arrow("line","raw"),"last"))
    expect(init(available,"inside"),("&&",(">=","end","0"),("<","end",("this.markdown.size",))))
    expect(decide["inner"][0],("physicalBreak","inside",((("out.plain.at","i"),"unicode"),),
           ("if","inside",((("this.markdown.at","end"),"unicode"),),"0"),("==",(arrow("line","body"),"last"),"i")))
    expect(decide["inner"][1],("=","at","end"))
    return program


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender SourceLex StringEditor IndexedRows Pieces ColumnKernel.
Record Island:=island { oldAt:nat; newAt:nat; kept:Text; deleted:Text; inserted:Text; final:bool }.
Fixpoint verify old new (changes:list Delta) x y :=
 match changes with
 | []=>if sameText (skipn x old) (skipn y new)
       then Some [island x y (skipn x old) [] [] true] else None
 | None::_=>None
 | Some (a,b,n,k)::rest=>
    if acceptsDelta x y a b n k (length old) (length new) then
    if sameText (selected old x (a-x)) (selected new y (b-y)) then
      match verify old new rest (a+n) (b+k) with
      | None=>None
      | Some more=>Some (island x y (selected old x (a-x))
                     (selected old a n) (selected new b k) false::more)
      end
    else None else None end.
Definition touched groups c:=any (fun g=>orb (any (Nat.eqb c) (deleted g))
                                            (any (Nat.eqb c) (inserted g))) groups.
Definition leftTrimmed groups g :=
 if andb (Nat.eqb (oldAt g) 0) (Nat.eqb (newAt g) 0) then kept g else dropWhile (touched groups) (kept g).
Definition selectedBand groups g:=
 let s:=leftTrimmed groups g in
 if final g then s else reverseText (dropWhile (touched groups) (reverseText s)).
Definition margin groups g:=length (kept g)-length (leftTrimmed groups g).
Definition issue groups g offset :=
 let skip:=margin groups g+offset in
 (oldAt g+skip,newAt g+skip).
"""
