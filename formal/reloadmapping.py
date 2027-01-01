"""Map the three saved navigation positions through the verified text
ranges. The same script can be interpreted by the piece-tree updater."""
if __package__:
    from .frames import methods,expect,init,returned,early,expr,checked,strip,unique
    from .viewport import walk
else:
    from frames import methods,expect,init,returned,early,expr,checked,strip,unique
    from viewport import walk


def extract_reload_mapping():
    m=methods("editor/reloadmapping.h","Logical::ReloadMapping",dict(point=4,move=6))
    m.update(methods("editor/editor.h","Editor",dict(sameReload=5,relocateView=4,installReload=7,
              reloadView=6,reloadRows=6,followPublished=2)))
    return lower(m)


def lower(m):
    start,each,end=m["point"]
    checked([expr(n["inner"][0]) for n in start["inner"]]==["0","0"],"both frontiers")
    expect(each["inner"][1]["inner"][0]["inner"][-1],"changes")
    before,inside,x,y=each["inner"][-1]["inner"]
    advance=("+","y",("-","p","x"))
    checked(early(before,advance)==("left","p","c.before",("==","c.removed","0"),"follow",("==","p","size")),
            "insertion affinity")
    local=("construct","int",("local",("-","p","c.before"),"c.added"))
    checked(early(inside,("+","c.after",local))==("<","p",("+","c.before","c.removed")),"clamp inside an edit")
    expect(x,("=","x",("+","c.before","c.removed")))
    expect(y,("=","y",("+","c.after","c.added")))
    returned(end,advance)
    equal,changes,validate,sizes,closure,ends,a,b,edge=m["move"]
    checked(early(equal,None)==("operator==","before","after"),"unchanged interval")
    expect(init(changes,"changes"),("changes","before","after"))
    call=init(validate,"valid")["inner"]
    checked([expr(i) for i in call[:4]]==["visitChanges","before","after","changes"],"shared delta validator")
    returned(unique(strip(call[4])["inner"][-1]["inner"]),True)
    checked([expr(n["inner"][-1]) for n in sizes["inner"]]==[("construct","int",(name+".size",))
            for name in ("before","after")],"local lengths")
    skip,offset,past,place,fix,done=init(closure,"relocate")["inner"][-1]["inner"]
    checked(early(skip,"pos")==("beforeCursor","pos","base"),"left wing unchanged")
    expect(init(offset,"p"),("-","pos","base"))
    checked(early(past,("+",("+","base","newSize"),("-","p","oldSize")))==(">","p","oldSize"),"right wing displacement")
    expect(init(place,"q"),("if","valid",("point","changes","oldSize","p","follow"),("qMin","p","newSize")))
    expect(fix["inner"][0],("&&",("&&",("&&",(">","q","0"),("<","q","newSize")),
           ((("operator[]","after",("-","q","1")),"isHighSurrogate"),)),((("operator[]","after","q"),"isLowSurrogate"),)))
    expect(fix["inner"][1],("--","q"))
    returned(done,("+","base","q"))
    checked([expr(n["inner"][0]) for n in ends["inner"]]==["anchor","focus"],"immutable endpoints")
    expect(a,("=","anchor",("operator()","relocate","a",("follow","a","b"))))
    expect(b,("=","focus",("operator()","relocate","b",("follow","b","a"))))
    expect(edge,("=","first",("operator()","relocate","first",True)))
    expect(unique(m["relocateView"]),("move","saved.anchor","saved.position","saved.first","base","before","after"))
    guard,res=m["sameReload"]
    checked(early(guard,False)==("||",("||",("||",("||",("||",("!","sameOwner"),"this.loading"),
             "this.page.linkPage"),"this.contentDirty"),("this.editingInlineContent",)),("operator!=","rich","this.html")),
             "only the active clean page")
    returned(res,("reuse","sameOwner",True,("||",("!","file"),("==","this.page.pureMarkdown",
          ("this.fileMarkdownMode","body","rich"))),("||",("ending.isEmpty",),("operator==","ending",("this.lineEndingName",))),
          ("operator==","rich","this.html"),("operator==",("this.serializedText","this.markdown"),"body")))
    disk=m["reloadView"]
    checked(early(disk[0],None)==("this.sameReload","body","rich","ending","file","sameOwner"),"skip before snapshots")
    expect(disk[5],("rendered.checkpointReload","previous"))
    expect(disk[6],("raw.checkpointReload","previous"))
    expect(m["followPublished"][5]["inner"][0],("this.sameReload","wire",("version.rich",),"ending","file",True))
    visible,saved,reset,load,exact,restore,follow=m["installReload"]
    expect(init(visible,"visible"),("if",("this.inSource",),("focusVisible",("*","this.source")),("focusVisible",("*","this.page"))))
    expect(init(saved,"saved"),("this.viewPosition",))
    expect(reset,("this.lastSwitch.reset",))
    expect(load["inner"][0],("||",("!","sameOwner"),("!",("this.reloadRows","body","rich","ending","file","saved","version"))))
    expect(load["inner"][1]["inner"][-1],("relocateView","saved","0","before",("operator()","contents")))
    expect(exact["inner"][0],("&&","exact",("==","exact.raw",("this.inSource",))))
    expect(exact["inner"][1]["inner"][0],("this.restoreView",("*","exact"),"default"))
    returned(exact["inner"][1]["inner"][1],None)
    expect(restore,("this.restoreView","saved","default"))
    expect(follow["inner"][0],"visible")
    case,src,body=follow["inner"][1]["inner"][0]["inner"]
    expect(case,"saved.raw")
    expect(src,("followFocus",("*","this.source")))
    expect(body,("followFocus",("*","this.page")))
    calls=[expr(n) for node in m["reloadRows"] for n in walk(node) if n.get("kind")=="CallExpr" and
           any(x.get("referencedDecl",{}).get("name")=="relocateView" for x in walk(n["inner"][0]))]
    checked(calls==[("relocateView","saved",("range.selectionStart",),("change.before.join","10"),(("operator->","it"),"text")),
                    ("relocateView","saved","at",("prior.mid","at",("-",("-",("+",("end.position",),("end.length",)),"1"),"at")),
                     ("part.text",))],"same transfer in both panes")
    return program


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender Native Pieces IndexedRows.
Require ReloadKernel.
Definition unchanged owner loading listing dirty inlineEdit file mode noEnding ending rich wire :=
 if orb (orb (orb (orb (orb (negb owner) loading) listing) dirty) inlineEdit) (negb rich) then false
 else ReloadKernel.reuse owner true (orb (negb file) mode) (orb noEnding ending) rich wire.
Definition reveal (visible exact sameView:bool):=andb visible (negb (andb exact sameView)).
Definition valid old new ds:=
 match applyDeltas old new (fun _ _ _ _=>true) ds 0 0 old with Some _=>true|None=>false end.
Fixpoint point ds size p follow x y:=
 match (ds:list Delta) with
 | []=>y+(p-x)
 | None::_=>0
 | Some (a,b,n,k)::t=>
    if ReloadKernel.left p a (Nat.eqb n 0) follow (Nat.eqb p size) then y+(p-x)
    else if Nat.ltb p (a+n) then b+ReloadKernel.local (p-a) k
    else point t size p follow (a+n) (b+k) end.
Definition splitPair s q:=andb (andb (andb (Nat.ltb 0 q) (Nat.ltb q (length s)))
 (high (get s (q-1)))) (low (get s q)).
Definition snap s q:=if splitPair s q then q-1 else q.
Definition relocate old new ds base pos follow:=
 if ReloadKernel.beforeCursor pos base then pos else
 let p:=pos-base in
 if Nat.ltb (length old) p then base+length new+(p-length old)
 else let q:=if valid old new ds then point ds (length old) p follow 0 0 else Nat.min p (length new) in
 base+snap new q.
Definition move old new ds base a b edge:=
 if sameText old new then (a,b,edge) else
 (relocate old new ds base a (ReloadKernel.follow a b),
  relocate old new ds base b (ReloadKernel.follow b a),relocate old new ds base edge true).
"""
