"""Track resource identity through fallback, notification and final read."""
if __package__:
    from .frames import methods,expr,expect,init,early,checked
    from .viewport import unique,walk
else:
    from frames import methods,expr,expect,init,early,checked
    from viewport import unique,walk


def extract_image_base():
    return lower(methods("editor/formatting.h","Formatting",{"picture":2}))


def lower(m):
    p=m["picture"]
    expect(init(p[4],"name"),("format.name",))
    expect(init(p[5],"originalName"),("original","format"))
    expect(init(p[7],"originalPath"),("localPath","base","originalName"))
    expect(init(p[8],"initialAngle"),((("format.property","Rotation"),"toDouble"),"default"))
    expect(p[11]["inner"][0],"editing")
    read,recover,current=p[11]["inner"][1]["inner"]
    expect(read,("operator=","originalImage",("read","originalPath")))
    expect(recover["inner"][0],("originalImage.isNull",))
    name,read,valid=recover["inner"][1]["inner"]
    expect(init(name,"displayedPath"),("localPath","base","name"))
    expect(read,("operator=","originalImage",("read","displayedPath")))
    expect(valid["inner"][0],("!",("originalImage.isNull",)))
    ref,path,reset=valid["inner"][1]["inner"]
    expect(ref,("operator=","originalName","name"))
    expect(path,("operator=","originalPath","displayedPath"))
    expect(reset,("=","initialAngle","0"))
    expect(current,("operator=","image","originalImage"))
    stream=p[56]["inner"][1]["inner"]
    expect(init(stream[6],"local"),((("construct","QFileInfo","originalPath"),"isFile"),))
    expect(stream[9]["inner"][0],"local")
    expect(stream[9]["inner"][1],("this.imageFiles.watch","originalPath"))
    receive=unique(n for n in walk(stream[13]) if n["kind"]=="LambdaExpr")["inner"][-1]["inner"]
    checked(early(receive[0],None)==("||",("originalName.isEmpty",),("operator!=","path","originalPath")),"watcher identity")
    expect(receive[1],("operator=","originalImage","updated"))
    enabled,read=p[59]["inner"]
    expect(enabled,("&&",("!",("originalName.isEmpty",)),("!",("originalPath.isEmpty",))))
    expect(init(read["inner"][0],"latest"),("read","originalPath"))
    expect(read["inner"][1]["inner"][0],("!",("latest.isNull",)))
    expect(read["inner"][1]["inner"][1],("operator=","originalImage","latest"))
    expect(p[65]["inner"][1],("operator=","finalImage",("originalImage.transformed",((("rect",),"rotate"),
                    "finalAngle","default"),"SmoothTransformation")))
    expect(p[66]["inner"][0],("||",("originalName.isEmpty",),("&&","rotated",("!",("asset","originalName")))))
    expect(p[66]["inner"][1],("operator=","originalName",("this.storeImage","originalImage")))
    expect(init(p[68],"finalName"),("if","rotated",("this.storeImage","finalImage"),"originalName"))
    expect(p[70],("format.setName","finalName"))
    enabled,set_,clear=p[71]["inner"]
    expect(enabled,"rotated")
    expect(set_["inner"][0],("format.setProperty","Original","originalName"))
    expect(set_["inner"][1],("format.setProperty","Rotation","finalAngle"))
    expect(clear["inner"][0],("format.clearProperty","Original"))
    expect(clear["inner"][1],("format.clearProperty","Rotation"))
    expect(p[75],("target.insertImage","format"))
    return program


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender IndexedRows.
Record Base:=base { name:Text; path:Text; pixels:nat; angle:nat }.
Definition acquire resolve read original visible rotation :=
 let file:=resolve original in let displayed:=resolve visible in
 match read file with
 | Some image=>Some (base original file image rotation)
 | None=>match read displayed with Some image=>Some (base visible displayed image 0)|None=>None end end.
Definition refresh b v:=base (name b) (path b) v (angle b).
Definition receive b (event:Text*nat) :=
 match name b with []=>b | _=>if sameText (fst event) (path b) then refresh b (snd event) else b end.
Fixpoint notices b events:=match events with []=>b|e::t=>notices (receive b e) t end.
Definition finish (read:Text->option nat) b:=
 match name b,path b with
 | [],_ | _,[]=>b
 | _,_=>match read (path b) with Some i=>refresh b i|None=>b end end.
Definition publish (rotate:nat->nat->nat) (store:nat->Text) (asset:Text->bool) b degrees :=
 let rotated:=negb (Nat.eqb degrees 0) in
 let source:=if orb (match name b with []=>true|_=>false end) (andb rotated (negb (asset (name b))))
     then store (pixels b) else name b in
 if rotated then (store (rotate (pixels b) degrees),Some (source,degrees)) else (source,None).
"""
