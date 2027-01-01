"""Extract the passive selection guards, the cursor and pointer routes,
and both saved tracks. Qt event coordinates, track ranges after delivery
and native motion are observations. No mask or expected outcome is supplied.
"""
if __package__:
    from .frames import methods, expect, init, returned, early
    from .viewport import ROOT, editor_declaration, expr, lower, unique, checked
else:
    from frames import methods, expect, init, returned, early
    from viewport import ROOT, editor_declaration, expr, lower, unique, checked


def fixed_track(record):
    fields=[(n["name"],n["type"]["qualType"]) for n in record["inner"] if n.get("kind")=="FieldDecl"]
    checked(fields==[("v","QScrollBar *"),("h","QScrollBar *"),("y","int"),("x","int"),
                     ("holdY","QSignalBlocker"),("holdX","QSignalBlocker"),("owner","const Viewpoint &")],
            "save coordinates before blocking both tracks")
    ctor=unique(n for n in record["inner"] if n.get("kind")=="CXXConstructorDecl" and
                any(c.get("kind")=="CompoundStmt" for c in n["inner"]))
    assigns=[(n["anyInit"]["name"],expr(unique(n["inner"]))) for n in ctor["inner"]
             if n["kind"]=="CXXCtorInitializer"]
    checked(assigns==[("v",((("view.area",),"verticalScrollBar"),)),
                      ("h",((("view.area",),"horizontalScrollBar"),)),
                      ("y",("this.v.value",)), ("x",("this.h.value",)),
                      ("holdY","this.v"), ("holdX","this.h"), ("owner","view")],
            "track identity and snapshot")
    expect(unique(ctor["inner"][-1]["inner"]),("++","this.owner.trackHolds"))
    dtor=unique(n for n in record["inner"] if n.get("kind")=="CXXDestructorDecl")
    previous,y,x,repair,release=dtor["inner"][-1]["inner"]
    expect(init(previous,"previous"),("this.v.value",))
    expect(y,("this.v.setValue","this.y"))
    expect(x,("this.h.setValue","this.x"))
    expect(repair["inner"][0],("&&",("this.owner.syncSourceTop.operator bool",),
                                         ("!=","previous",("this.v.value",))))
    expect(repair["inner"][1],("operator()","this.owner.syncSourceTop",("-","previous",("this.v.value",))))
    expect(release,("--","this.owner.trackHolds"))


def controls(record):
    source=(ROOT/"src/editor/viewpoint.h").read_bytes()
    def spelling(node):
        a,b=node["range"]["begin"],node["range"]["end"]
        return source[a["offset"]:b["offset"]+b["tokLen"]].decode()
    def method(name):
        node=unique(n for n in record["inner"] if n.get("name")==name)
        return unique(n for n in node["inner"] if n["kind"]=="CompoundStmt")["inner"]
    def delegates(call,route,args,native,params):
        member,*values,callback=call["inner"]
        checked(spelling(member)=="surface."+route,"host motion entry")
        checked(list(map(expr,values))==args,"original host arguments")
        native_call=unique(callback["inner"][-1]["inner"])
        target,*arguments=native_call["inner"]
        checked(spelling(target)=="Base::"+native and list(map(expr,arguments))==params,"one native delivery")
    for kind in ("Press","DoubleClick","Move","Release"):
        name="mouse"+kind+"Event"
        delegates(unique(method(name)),"pointerSelection",[("*","event")],name,["event"])
    target,place=method("setTextCursor")
    expect(init(target,"target"),("this.surface.insertionStop","c","default"))
    delegates(place,"placeCursor",["target",("this.canMoveCaret",)],"setTextCursor",["target"])
    delegates(unique(method("ensureCursorVisible")),"revealCursor",[],"ensureCursorVisible",[])


def route(m):
    invalid,passive,layout,native,unstable,offscreen,final=m["prepareCaret"]
    fail=("||",("target.isNull",),("!=",("target.document",),("this.document",)))
    checked(early(invalid,False)==("||",("||","this.trackHolds",fail[1]),fail[2]),"track and owner")
    checked(early(passive,False)==("preserve",("target.hasSelection",),"reveal"),"before layout")
    expect(init(layout,"layout"),("this.readLayout",))
    checked(early(native,True)==("!","layout"),"native layout")
    checked(early(unstable,False)==("||",("this.publishing",),("layout.pendingEdit",)),"stable projection")
    outside=("!",((("layout.blocks",),"contains"),("target.blockNumber",)))
    expect(offscreen["inner"][0],outside)
    allow,project,move,_=offscreen["inner"][1]["inner"]
    checked(early(allow,False)==("!","allowMotion"),"navigation permitted")
    expect(project["inner"][0],("!",("layout.current",)))
    expect(project["inner"][1],("this.reproject",))
    checked(early(move,False)==("&&",outside,("!",("this.prepareMotion",("target.position",),"0",False))),
            "coordinates after reprojection")
    returned(final,("!",((("this.caret","target"),"isEmpty"),)))
    invalid,prepared,hold,send=m["placeCursor"]
    checked(early(invalid,None)==fail,"same document")
    expect(prepared["inner"][0],("this.prepareCaret","target","allowMotion","default"))
    call,stop=prepared["inner"][1]["inner"]
    expect(call,("native",))
    returned(stop,None)
    expect(init(hold,"hold","const FixedTrack"),("this.keepTrack",))
    expect(send,("native",))
    before,explicit,_,send=m["revealCursor"]
    expect(init(before,"c"),("this.cursor",))
    checked(early(explicit,None)==("!",("this.prepareCaret","c",True,True)),"explicit reveal")
    expect(send,("native",))
    left,point,size,inside,policy=m["pointerSelection"]
    expect(init(left,"left"),("if",("==",("event.type",),"MouseMove"),
            ((("event.buttons",),"testFlag"),"LeftButton"),("==",("event.button",),"LeftButton")))
    expect(init(point,"point"),("event.position",))
    expect(init(size,"size"),((((("this.area",),"viewport"),),"size"),))
    bounds=lower(expr(init(inside,"inside")),{
        (">=",("point.x",),"0"):"west",("<",("point.x",),("size.width",)):"east",
        (">=",("point.y",),"0"):"north",("<",("point.y",),("size.height",)):"south"})
    guard,locked,free=policy["inner"]
    expect(guard,("holdPointer","left","inside"))
    hold,send=locked["inner"]
    expect(init(hold,"hold","const FixedTrack"),("this.keepTrack",))
    expect(send,("native",))
    expect(unique(free["inner"]),("native",))
    before,check,after=m["makeRoomBelow"]
    y=((("this.offset",),"y"),)
    expect(init(before,"before"),y)
    expect(check["inner"][0],("&&",("&&",(">","requested","0"),(">","room","0")),
        ("panelScroll",((("this.cursor",),"hasSelection"),),((("mouseButtons",),"testFlag"),"LeftButton"),
        ("!=","this.trackHolds","0"),("this.publishing",),((("this.pendingTrack",),"has_value"),))))
    expect(check["inner"][1],("this.scrollTo",("+","before",("qMin","room","requested"))))
    returned(after,("-",y,"before"))
    return program.replace("@INSIDE@",bounds)


def extract_selection_track(translate_header, path):
    m=methods("editor/viewpoint.h","Rendering::Viewpoint",dict(
        prepareCaret=3,placeCursor=3,pointerSelection=2,makeRoomBelow=2,revealCursor=1))
    fixed_track(editor_declaration("viewpoint.h","Rendering::Viewpoint::FixedTrack","CXXRecordDecl","FixedTrack"))
    host=editor_declaration("viewpoint.h","Rendering::ViewportControl","ClassTemplateDecl","ViewportControl")
    controls(unique(n for n in host["inner"] if n.get("completeDefinition") and n["kind"]=="CXXRecordDecl"))
    return translate_header(path,"SelectionTrackKernel")+route(m)


program="""
Inductive Route := Skip | Held | Native.
Record Geometry:=geometry {
  projected:bool; publishing:bool; pendingEdit:bool; outside:bool;
  allowMotion:bool; stillOutside:bool; motion:bool; measured:bool
}.
Definition prepare (held valid selected reveal:bool) g :=
 if orb held (negb valid) then false else
 if preserve selected reveal then false else
 if negb (projected g) then true else
 if orb (publishing g) (pendingEdit g) then false else
 if outside g then
    if negb (allowMotion g) then false else
    if andb (stillOutside g) (negb (motion g)) then false else measured g
 else measured g.
Definition install held valid selected g :=
 if valid:bool then (if prepare held true selected false g then Native else Held) else Skip.
Definition inside (west east north south:bool) := @INSIDE@.
Definition pointer move buttons button west east north south :=
 if holdPointer (if move:bool then buttons else button) (inside west east north south)
 then Held else Native.
Definition popup (requested room selected dragging held busy pending:bool) :=
 andb (andb requested room) (panelScroll selected dragging held busy pending).
(* A track model includes both coordinates. Qt clamps the saved value
   to the range still available when the guard is destroyed. *)
Definition Track := (nat*nat)%type.
Definition clamp (limit value:Track) : Track :=
 (Nat.min (fst value) (fst limit),Nat.min (snd value) (snd limit)).
Definition finish action (limit start attempt:Track) :=
 match action with Skip=>start | Held=>clamp limit start | Native=>attempt end.
"""
