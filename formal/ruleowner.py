"""Horizontal rule input, silent rank binding and the EOF writeback."""
if __package__:
    from .frames import methods,expect,init,returned,early,arrow
    from .viewport import checked,unique,expr
else:
    from frames import methods,expect,init,returned,early,arrow
    from viewport import checked,unique,expr


def extract_rule_owner():
    m=methods("document/ruleownership.h","Markdown::RuleOwnership",dict(candidate=1))
    m.update(methods("editor/bodyowners.h","Logical::BodyOwners",dict(bindLines=5,bindRules=3,ruleAt=1,bind=5)))
    m.update(methods("document/sourceformat.cpp","SourceFormat::OriginRuns",dict(describe=3,description=1)))
    m.update(methods("editor/editor.h","Editor",dict(writeRules=2,writeBreaks=2)))
    m.update(methods("document/markdownblocks.h","Markdown::BlockBoundary",dict(end=1,additional=1,lineFeeds=1)))
    return lower(m)


def binding(m):
    mark,count,loop,done=m["candidate"]
    expect(init(mark,"mark"),"0")
    expect(init(count,"count"),"0")
    expect(loop["inner"][1]["inner"][0]["inner"][-1],"line")
    unit,skip,stop,save,bump=loop["inner"][-1]["inner"]
    expect(init(unit,"unit"),("c.unicode",))
    expect(skip["inner"][0],("padding","unit",("!","mark")))
    checked(skip["inner"][1]["kind"]=="ContinueStmt","only padding")
    checked(early(stop,False)==("||",("!",("mark","unit")),("&&","mark",("!=","mark","unit"))),"one mark kind")
    expect(save,("=","mark","unit"))
    expect(bump,("++","count"))
    returned(done,("enough","count"))
    expect(m["bind"][14],("this.rulers.clear",))
    expect(init(m["bind"][15],"literal"),("if",("blocks.any",("|","Fence","Ruler")),"doc","nullptr"))
    silent=m["bindLines"][6]["inner"][-1]["inner"][10]
    expect(silent["inner"][0],("&&",("&&",("!","delimiter"),("!","display")),"silent"))
    guard,record=silent["inner"][1]["inner"][0]["inner"]
    expect(guard,("&&","document",("||",("candidate","line"),("candidate",("tablePayload","line")))))
    expect(record,("candidates.append",("construct","RuleRow",("fields","y",("operator*","left")))))
    expect(m["bindLines"][7]["inner"][-1]["inner"][1],("this.bindRules","candidates","body","document"))
    start,_,limit,_,loop=unique(m["bindRules"])["inner"]
    expect(init(start,"i"),"0")
    expect(limit,("<","i",("rows.size",)))
    at,lower,group,points,scan,check,store=loop["inner"]
    expect(init(at,"start"),"i")
    expect(init(lower,"lower"),(("rows.at","i"),"lower"))
    expect(group["inner"][0],("&&",("<","i",("rows.size",)),("==",(("rows.at","i"),"lower"),"lower")))
    expect(group["inner"][1],("++","i"))
    expect(init(points,"points"),("defaultValue","QList<int>"))
    first,_,bound,step,body=scan["inner"]
    expect(init(first,"p"),"lower")
    expect(bound,("&&",("<","p",("body.size",)),("operator==",("operator[]","body","p"),"10")))
    expect(step,("++","p"))
    block,choose=body["inner"]
    expect(init(block,"b"),("document.findBlock","p"))
    expect(choose["inner"][0],("&&",("&&",("&&",("==",("b.position",),"p"),("==",("b.length",),"1")),
        ("horizontalRule","b")),("!",((("construct","QTextCursor","b"),"currentTable"),))))
    expect(choose["inner"][1],("points.append","p"))
    expect(check["inner"][0],("!",("aligned",("-","i","start"),("points.size",))))
    checked(check["inner"][1]["kind"]=="ContinueStmt","no guessed rank")
    first,_,bound,step,save=store["inner"]
    expect(init(first,"k"),"0")
    expect(bound,("<","k",("points.size",)))
    expect(step,("++","k"))
    expect(save,("this.rulers.insert",("points.at","k"),(("rows.at",("+","start","k")),"source")))
    find,missing,value=m["ruleAt"]
    expect(init(find,"it"),("this.rulers.constFind","oldPosition"))
    checked(early(missing,("defaultValue","std::optional<Slice>"))==("operator==","it",("this.rulers.cend",)),"bound rank")
    returned(value,("it.value",))


def writer(m):
    issue,valid,done=m["writeBreaks"][0]["inner"]
    expect(init(issue,"rules"),("this.writeRules","g","first"))
    expect(valid,("rules.operator bool",))
    returned(done,"rules")
    gate,base,stop,bounds,edges,loop,range_,left,right,following,pre,post,initial,terminal,gap,send=m["writeRules"]
    none=("defaultValue","std::optional<Written>")
    checked(early(gate,none)==("!",("deletion","g.removed","g.length","g.start",("first.position",),
            ("!=",((("construct","QTextCursor","first"),"currentTable"),),"nullptr"))),"only structural deletion")
    expect(init(base,"base"),"this.bodyBaseline.visible")
    expect(init(stop,"from"),("+","g.before","g.removed"))
    total=("base.text.size",)
    checked(early(bounds,none)==("||",("||",(">","from",total),("&&","g.start",
           ("!=",("base.original",("-","g.start","1")),("-","g.before","1")))),
           ("if",("==","g.start",("base.runs.covered",)),("!=","from",total),
           ("!=",("base.original","g.start"),"from"))),"check both anchors")
    checked([(x["name"],expr(x["inner"][0])) for x in edges["inner"]]==
            [("begin",("-","1")),("end",("-","1"))],"empty extent")
    begin,_,cond,step,body=loop["inner"]
    expect(init(begin,"i"),"g.before")
    expect(cond,("<","i","from"))
    expect(step,("++","i"))
    lf,find,guard,first,finish=body["inner"]
    checked(early(lf,none)==("operator!=",("base.text.at","i"),"10"),"structural LF")
    expect(init(find,"row"),("this.bodyOwners.ruleAt","i"))
    a,z=arrow("row","first"),arrow("row","last")
    checked(early(guard,none)==("||",("||",("||",("!",("row.operator bool",)),("<",a,"0")),
            ("<=",z,a)),(">",z,("this.markdown.size",))),"owned row")
    test,save,middle=first["inner"]
    expect(test,("<","begin","0"))
    expect(save,("=","begin",a))
    order,scan=middle["inner"]
    checked(early(order,none)==(">=","end",a),"ordered disjoint ranges")
    begin,_,cond,step,deny=scan["inner"]
    expect(init(begin,"j"),"end")
    expect(cond,("<","j",a))
    expect(step,("++","j"))
    checked(early(deny,none)==("operator!=",("this.markdown.at","j"),"10"),"no hidden text in gaps")
    expect(finish,("=","end",z))
    checked([(x["name"],expr(x["inner"][0])) for x in range_["inner"]]==
            [("low","begin"),("high","end")],"initial boundaries")
    expect(left["inner"][0],("&&","low",("operator==",("this.markdown.at",("-","low","1")),"10")))
    expect(left["inner"][1],("--","low"))
    expect(right["inner"][0],("&&",("<","high",("this.markdown.size",)),("operator==",("this.markdown.at","high"),"10")))
    expect(right["inner"][1],("++","high"))
    expect(init(following,"following"),("<","high",("this.markdown.size",)))
    expect(init(pre,"left"),("if","low",("construct","int",("extra",("-","begin","low"))),"begin"))
    expect(init(post,"right"),("construct","int",("extra",("-","high","end"))))
    expect(init(initial,"terminal"),"0")
    expect(terminal["inner"][0],("!","following"))
    blanks,remain,prev,walk,table,marker,which,feeds=terminal["inner"][1]["inner"]
    expect(init(blanks,"blanks"),"0")
    b,_,active,move,body=remain["inner"]
    expect(init(b,"b"),"first")
    expect(active,("b.isValid",))
    expect(move,("operator=","b",("b.next",)))
    guard,bump=body["inner"]
    checked(early(guard,none)==("||",("!=",("b.length",),"1"),("!",("bodyLine","b"))),"blank-only suffix")
    expect(bump,("++","blanks"))
    expect(init(prev,"prior"),("first.previous",))
    expect(walk["inner"][0],("&&",("&&",("prior.isValid",),("==",("prior.length",),"1")),("bodyLine","prior")))
    expect(walk["inner"][1]["inner"][0],("++","blanks"))
    expect(walk["inner"][1]["inner"][1],("operator=","prior",("prior.previous",)))
    expect(init(table,"frame"),("&&",("prior.isValid",),((("construct","QTextCursor","prior"),"currentTable"),)))
    expect(marker["inner"][0],"frame")
    prefix,cut=marker["inner"][1]["inner"]
    expect(init(prefix,"marker"),"tableContinuation")
    expect(cut["inner"][0],("&&",("&&",(">","low",("marker.size",)),
           ((((("construct","QStringView","this.markdown"),"first"),"low"),"endsWith"),"marker","default")),
           ("operator==",("this.markdown.at",("-",("-","low",("marker.size",)),"1")),"10")))
    expect(cut["inner"][1],("-=","low",("+",("construct","int",("marker.size",)),"1")))
    expect(init(which,"kind"),("if","frame","Table",("if",("prior.isValid",),("blockKind","prior"),("if","low","Body","Start"))))
    expect(feeds,("=","terminal",((("end","kind"),"lineFeeds"),"blanks")))
    expect(init(gap,"gap"),("separation",(">","low","0")))
    returned(send,("construct","Written",("fields","g.before","g.removed","0","low","high",
       ("rect",("if","following",("+",("+","left","right"),"gap"),"terminal"),"10"),*("fieldDefault",)*4,
       ("defaultValue","std::shared_ptr<const Boundary>"))))


def lower(m):
    binding(m)
    writer(m)
    terminal=m["describe"][2]["inner"][1]["inner"][0]
    expect(terminal["inner"][0],("==","g.start",("this.covered",)))
    own,store,done=terminal["inner"][1]["inner"]
    expect(own,("operator=","writing.source",("ownedText",("move","writing.source"))))
    expect(store,("operator=","this.endWriting",("make_shared",("move","writing"))))
    returned(done,True)
    epoch,query=m["description"][:2]
    checked(early(epoch,"nullptr")==("!",("g.current",("*","this"))),"matching revision")
    expect(query["inner"][0],("&&",("&&",("!","g.length"),("==","g.start",("this.covered",))),
                               ("this.endWriting.operator bool",)))
    get,result=query["inner"][1]["inner"]
    expect(init(get,"w"),("operator*","this.endWriting"))
    returned(result,("if",("&&",("&&",("==","w.body","g.before"),("==","w.consumed","g.removed")),
                      ("!","w.units")),("&","w"),"nullptr"))
    return program+boundary(m)


def boundary(m):
    returned(unique(m["additional"]),("if",(">","feeds","this.separators"),("-","feeds","this.separators"),"0"))
    returned(unique(m["lineFeeds"]),("+","this.separators",("if",(">","blocks","this.implicit"),("-","blocks","this.implicit"),"0")))
    switch,_=m["end"]
    expect(switch["inner"][0],"kind")
    forms=[]
    cases=[]
    for item in switch["inner"][1]["inner"]:
        labels=[]
        while item["kind"]=="CaseStmt":
            name,item=item["inner"]
            labels.append("K"+expr(unique(name["inner"])))
        tag,a,b=expr(unique(item["inner"]))
        checked(tag=="fields" and a.isdecimal() and b.isdecimal(),"block boundary")
        forms.extend(labels)
        cases.append(" | "+" | ".join(labels)+f"=>({a},{b})")
    return """
Inductive Kind := """+" | ".join(forms)+""".
Definition endOf k := match k with
"""+"\n".join(cases)+"""
 end.
Definition lineFeeds k blocks :=
 let '(s,i):=endOf k in s+(if Nat.ltb i blocks then blocks-i else 0).
Definition reopenCount k feeds :=
 let '(s,i):=endOf k in i+(if Nat.ltb s feeds then feeds-s else 0).
"""


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender RuleProgram BreakProgram.
Fixpoint recognize m n (s:Text) :=
 match s with
 | []=>enough n
 | c::t=>if padding c (Nat.eqb m 0) then recognize m n t
    else if andb (mark c) (orb (Nat.eqb m 0) (Nat.eqb m c))
         then recognize c (S n) t else false end.
Definition candidate s:=recognize 0 0 s.
Record Row:=row {left:nat; right:nat}.
Record Fact:=fact {pos:nat; width:nat; ruler:bool; grid:bool}.
Fixpoint points p (body:Text) (block:nat->Fact) :=
 match body with
 | []=>[]
 | c::t=>if Nat.eqb c LF then
     let b:=block p in let tail:=points (S p) t block in
     if andb (andb (andb (Nat.eqb (pos b) p) (Nat.eqb (width b) 1)) (ruler b)) (negb (grid b))
     then p::tail else tail
   else [] end.
Fixpoint zip (rs:list Row) (ps:list nat) :=
 match rs,ps with r::t,p::more=>(p,r)::zip t more | _,_=>[] end.
Definition bind rs ps:=if aligned (length rs) (length ps) then zip rs ps else [].
Fixpoint ruleAt p (pairs:list (nat*Row)) :=
 match pairs with []=>None | (k,r)::t=>if Nat.eqb p k then Some r else ruleAt p t end.
Fixpoint onlyLF (s:Text) :=
 match s with []=>true|c::t=>andb (Nat.eqb c LF) (onlyLF t) end.
Definition between (source:Text) a z :=
 andb (Nat.ltb a z) (onlyLF (selected source a (z-a))).
Definition inside source r:=andb (Nat.ltb (left r) (right r)) (Nat.leb (right r) (length (source:Text))).
Definition next source last r:=andb (inside source r)
 (match last with None=>true|Some a=>between source a (left r) end).
Fixpoint gather source index p n (body:Text) last :=
 match n,body with
 | 0,_=>Some []
 | S k,c::t=>match ruleAt p index with
    | None=>None
    | Some r=>if andb (Nat.eqb c LF) (next source last r) then
         match gather source index (S p) k t (Some (right r)) with
         | None=>None | Some rs=>Some (r::rs) end
      else None end
 | _,_=>None end.
Definition permits leftOld rightOld before from at_ size oldSize :=
 andb (Nat.leb from oldSize) (andb (orb (Nat.eqb at_ 0) (Nat.eqb leftOld (before-1)))
  (if Nat.eqb at_ size then Nat.eqb from oldSize else Nat.eqb rightOld from)).
Definition joins prior following terminal l r :=
 if following:bool then ((if prior:bool then extra l else l)+extra r)+separation prior else terminal.
Definition replacement prior following terminal l r := breaks (joins prior following terminal l r).
Record Note:=note {bodyAt:nat; consumed:nat; added:nat; data:Text}.
Definition endNote same len at_ covered before removed stored :=
 if andb (andb same (Nat.eqb len 0)) (Nat.eqb at_ covered) then
 match stored with None=>None | Some w=>
   if andb (andb (Nat.eqb (bodyAt w) before) (Nat.eqb (consumed w) removed)) (Nat.eqb (added w) 0)
   then Some w else None end else None.
"""
