"""Image data channels, from the original Qt properties to a literal suffix.

MD4C supplies decoded text events. The exported label uses the ordinary
LinkText encoder. The last separator eligible to introduce dimensions
must belong to a final uninterrupted run of plain source events.
"""
if __package__:
    from .frames import methods, expect, init, checked, returned, early, expr, strip
    from .viewport import editor_declaration, walk
else:
    from frames import methods, expect, init, checked, returned, early, expr, strip
    from viewport import editor_declaration, walk


def strings(n):
    return [x["value"] for x in walk(n) if x.get("kind")=="StringLiteral"]


def read(m):
    entry,append=m["append"]
    flag,clear,loop=entry["inner"]
    expect(flag,("!","literal"))
    expect(clear,("=","this.marker",("-","1")))
    start,_,guard,inc,remember=loop["inner"]
    expect(init(start,"i"),"0")
    expect(guard,("<","i",("part.size",)))
    expect(inc,("++","i"))
    expect(remember["inner"][0],("delimiter",((("part.at","i"),"unicode"),)))
    expect(remember["inner"][1],("=","this.marker",("+",("this.value.size",),"i")))
    expect(append,("operator+=","this.value","part"))
    decode,dispatch=m["text"][1:3]
    expect(decode["inner"][0],("==","type","MD_TEXT_ENTITY"))
    expect(decode["inner"][1],("operator=","value",("decodeEntities","value")))
    expect(dispatch["inner"][0],"this.imageDepth")
    expect(dispatch["inner"][1]["inner"][0],("this.alt.append","value",("==","type","MD_TEXT_NORMAL")))
    guard,send=m["close"][2]["inner"]
    expect(guard,("&&",("==","type","MD_SPAN_IMG"),("!",("--","this.imageDepth"))))
    checked([expr(i) for i in send["inner"]]==[("this.alt.finish","this.image"),
            ("this.insertImage","this.image")],"resolve image label before insertion")
    guarded,alt,reset,clear=m["finish"]
    expect(guarded["inner"][0],(">=","this.marker","0"))
    extent,keep=guarded["inner"][1]["inner"]
    expect(init(extent,"size"),("dimensions",((("construct","QStringView","this.value"),"sliced"),"this.marker")))
    expect(keep["inner"][0],(">",("size.width",),"0"))
    w,h,count,cut=keep["inner"][1]["inner"]
    expect(w,("image.setWidth",("size.width",)))
    expect(h["inner"][0],(">",("size.height",),"0"))
    expect(h["inner"][1],("image.setHeight",("size.height",)))
    expect(count,("image.setProperty","ExplicitSize",("if",(">",("size.height",),"0"),"2","1")))
    expect(cut,("this.value.truncate","this.marker"))
    expect(alt,("image.setProperty","ImageAltText","this.value"))
    expect(reset,("this.value.clear",))
    expect(clear,("=","this.marker",("-","1")))
    empty,acc,visit,finish=m["number"]
    checked(early(empty,"0")==("!",("validWidth",("digits.size",))),"bounded digit count")
    expect(init(acc,"result"),"0")
    expect(visit["inner"][1]["inner"][0]["inner"][-1],"digits")
    guard,step=visit["inner"][-1]["inner"]
    checked(early(guard,"0")==("!",("digit",("ch.unicode",))),"ASCII digit")
    expect(step,("=","result",("-",("+",("*","10","result"),("ch.unicode",)),"48")))
    returned(finish,("construct","int",("bounded","result")))
    prefix,split,one,height,both=m["dimensions"]
    pipe,consume,other=prefix["inner"]
    expect(pipe,("suffix.startsWith","124"))
    expect(consume,("operator=","suffix",("suffix.sliced","1")))
    checked(strings(other["inner"][0])==['u";size="'],"cell suffix")
    expect(other["inner"][1],("operator=","suffix",("suffix.sliced","6")))
    expect(init(split,"x"),("suffix.indexOf","120","default","default"))
    expect(one["inner"][0],("<","x","0"))
    checked([expr(k) for k in strip(one["inner"][1]["inner"][0])["inner"]]==
            [("number","suffix"),"0"],"single dimension")
    expect(init(height,"height"),("number",("suffix.sliced",("+","x","1"))))
    returned(both,("if","height",("rect",("number",("suffix.first","x")),"height"),("rect",)))


def write(m):
    image=m["imageMarkup"]
    expect(init(image[1],"alt"),("encode",("img.stringProperty","ImageAltText")))
    expect(init(image[2],"placement"),("read","f",("!","pure")))
    enabled,branch=image[3]["inner"]
    expect(enabled,"placement.width")
    marker,width,second=branch["inner"]
    op,dst,choice=strip(marker)["inner"]
    expect(op,"operator+=")
    expect(dst,"alt")
    expect(strip(choice)["inner"][0],"cell")
    checked(strings(choice)==['";size="','"|"'],"size markers")
    expect(width,("operator+=","alt",("digits","placement.width")))
    expect(second["inner"][0],"placement.height")
    op,dst,term=strip(second["inner"][1])["inner"]
    expect(op,"operator+=")
    expect(dst,"alt")
    op,x,h=strip(term)["inner"]
    expect(op,"operator+")
    checked(strings(x)==['"x"'],"height separator")
    expect(h,("digits","placement.height"))
    digits,loop,result=m["digits"]
    expect(init(digits,"digits"),("defaultValue","QString"))
    checked(loop["kind"]=="DoStmt","emit a digit before checking the quotient")
    body,more=loop["inner"]
    add,advance=body["inner"]
    expect(add,("digits.prepend",("construct","QChar",("construct","char16_t",
               ("+","48",("%","value","10"))))))
    expect(advance,("/=","value","10"))
    expect(more,"value")
    returned(result,"digits")
    _,axes,w,h,width,height,original,angle,result=m["read"]
    expect(init(axes,"axes"),("f.intProperty","ExplicitSize"))
    for local,axis,node in [("w","Width",w),("h","Height",h)]:
        expect(init(node,local),("if",("f.hasProperty","Wanted"+axis),
            ("f.doubleProperty","Wanted"+axis),("baseImage"+axis,"f")))
    expect(width,("=","result.width",("construct","int",("widthFor","keepImplicit","axes",("pixels","w")))))
    expect(height,("=","result.height",("construct","int",("heightFor","axes","result.width",("pixels","h")))))
    expect(original,("operator=","result.original",("f.stringProperty","Original")))
    expect(angle,("=","result.angle",("f.doubleProperty","Rotation")))
    returned(result,"result")
    sizes,zoom,display,explicit,wantW,wantH=m["setSize"]
    checked([(v["name"],expr(v["inner"][-1])) for v in sizes["inner"]]==
        [("w",("qMax","1",("pixels","width"))),("h",("qMax","1",("pixels","height")))],"source pixels")
    expect(zoom,("=","zoom",("usableFactor","zoom")))
    expect(display,("setDisplayImageSize","image",("*","w","zoom"),("*","h","zoom"),"zoom"))
    expect(explicit,("image.setProperty","ExplicitSize","2"))
    expect(wantW,("image.clearProperty","WantedWidth"))
    expect(wantH,("image.clearProperty","WantedHeight"))
    expect(init(image[4],"title"),("img.stringProperty","ImageTitle"))
    expect(init(image[5],"angle"),"placement.angle")
    expect(init(image[6],"rotated"),("&&",("!","pure"),("usable","angle","placement.original")))
    expect(image[7]["inner"][0],"rotated")
    expect(image[7]["inner"][1],("operator=","title",("write","angle","title","placement.original")))
    # Lower the three literal ranges from the nested concatenation.
    # Keep the destination producer distinct from the label writer.
    def split(node):
        op,a,b=strip(node)["inner"]
        expect(op,"operator+")
        return a,b
    dest,close=split(image[8]["inner"][0])
    before,target=split(dest)
    prefix,between=split(before)
    opening,label=split(prefix)
    expect(label,"alt")
    expect(target,("linkTarget",("img.name",),"title","rotated"))
    returned(m["operator=="][0],("&&",("&&",("&&",("==","this.width","other.width"),
        ("==","this.height","other.height")),("operator==","this.original","other.original")),
        ("==","this.angle","other.angle")))

    def units(n):
        import json
        literal=strip(n)
        checked(literal["kind"]=="StringLiteral","fixed wrapper")
        return "::".join(str(c) for c in json.loads(literal["value"]).encode("ascii"))+"::[]"
    return """Definition imageWire (label target:Text) : Text :=
 (%s)++label++(%s)++target++(%s).
""" % (units(opening),units(between),units(close))


def extract_labels(translate,path):
    m=methods("document/imagelabel.h","Markdown::ImageLabel",
              {"append":2,"number":1,"dimensions":1,"finish":1})
    m.update(methods("document/markdownreader.cpp","Markdown::(anonymous namespace)::Reader",
                     {"close":1,"text":2}))
    m.update(methods("document/markdown.h","ImageMeta::Placement",{"operator==":1,"read":2,"setSize":4}))
    m.update(methods("document/linktext.h","Markdown::LinkText",{"digits":1}))
    for key in ["imageMarkup"]:
        m[key]=editor_declaration("../document/markdownwriter.cpp","Markdown::(anonymous namespace)::"+key,
                                   "FunctionDecl",key,definition=True)["inner"][-1]["inner"]
    read(m)
    wrapper=write(m)
    return translate(path,"ImageLabelKernel")+program+wrapper


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender AuthoringProgram.
Definition Event:=(bool*nat)%type.
Definition plain (x:nat):Event:=(true,x).
Definition quoted (x:nat):Event:=(false,x).
Fixpoint scan (events:list Event) i (prior:option nat) :=
 match events with
 | []=>prior
 | (literal,c)::rest=>
   let next:=if literal then (if delimiter c then Some i else prior) else None in
   scan rest (S i) next
 end.
Fixpoint decimal (s:Text) acc :=
 match s with
 | []=>bounded acc
 | c::rest=>if digit c then decimal rest (10*acc+c-48) else 0 end.
Definition number (s:Text) := if validWidth (length s) then decimal s 0 else 0.
Fixpoint aroundX (s:Text) : Text*option Text :=
 match s with
 | []=>([],None)
 | 120::rest=>([],Some rest)
 | c::rest=>let '(l,r):=aroundX rest in (c::l,r)
 end.
Definition dimensions (s:Text) : option (Text*Text) :=
 match s with
 | 124::rest | 59::115::105::122::101::61::rest=>
    match aroundX rest with
    | (w,None)=>if Nat.eqb (number w) 0 then None else Some (w,[])
    | (w,Some h)=>if orb (Nat.eqb (number h) 0) (Nat.eqb (number w) 0)
                  then None else Some (w,h)
    end
 | _=>None end.
Definition values (events:list Event) := map (@snd bool nat) events.
Definition finish events :=
 let s:=values events in
 match scan events 0 None with
 | Some i=>match dimensions (skipn i s) with
   | Some sizes=>(firstn i s,Some sizes)
   | None=>(s,None) end
 | None=>(s,None) end.
Definition header (cell:bool):Text :=
 if cell then 59::115::105::122::101::61::[] else [124].
Definition sized cell w h := header cell++w++match h with []=>[] | _=>120::h end.
Definition writeAlt text suffix := writeLabel text++suffix.
(* A run out of fuel is a distinct result. Canonical dimensions must
   terminate, emit exactly the specified axes and fit the reader. *)
Fixpoint printDigits fuel value (tail:Text) : option Text :=
 match fuel with
 | 0=>None
 | S k=>let ds:=(48+Nat.modulo value 10)::tail in
   let q:=Nat.div value 10 in
   if Nat.eqb q 0 then Some ds else printDigits k q ds end.
Definition printAxes cell w h :=
 if Nat.eqb w 0 then Some [] else
 match printDigits 4 w [] with
 | None=>None
 | Some x=>if Nat.eqb h 0 then Some (header cell++x)
    else match printDigits 4 h [] with
      | None=>None | Some y=>Some (header cell++x++120::y) end end.
Definition printAlt text cell pure axes width height :=
 let w:=widthFor (negb pure) axes width in let h:=heightFor axes w height in
 match printAxes cell w h with
 | None=>None | Some suffix=>Some (writeAlt text suffix) end.
"""
