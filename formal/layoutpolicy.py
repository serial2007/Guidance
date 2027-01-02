"""Public file ingress and device-independent monospace measurements.
A font engine reports an advance. No rounding to integral pixel widths
is licensed by the geometry proof."""
if __package__:
    from .frames import init,expect,returned,early,checked,expr,strip,methods
    from .viewport import editor_declaration,unique
else:
    from frames import init,expect,returned,early,checked,expr,strip,methods
    from viewport import editor_declaration,unique


def extract_layout_policy():
    m=methods('editor/writingpage.h','WritingPage',dict(tabGrid=3,setTabGrid=4,
              handleCodeBlockKeyPress=1,insertDocument=3))
    for name in ("spaceCell","tabAdvance","tabWidth","indentation","get"):
        m[name]=editor_declaration('monometrics.h','MonoMetrics::'+name,'FunctionDecl',name,
                                   definition=True)['inner'][-1]['inner']
    m["columns"]=editor_declaration('monometrics.h','MonoMetrics::TabColumns','VarDecl','TabColumns')
    return render(m)


def render(m):
    cols=expr(m["columns"]["inner"][0])
    checked(str(cols).isdigit() and int(cols)>0,"positive integral column count")
    spaces,done=m["indentation"]
    checked([expr(n) for n in init(spaces,"spaces")["inner"]]==["TabColumns","32"],"exact indentation")
    returned(done,"spaces")
    expect(init(m["handleCodeBlockKeyPress"][7],"unit"),("indentation",))
    measure,good,zero,fallback=m["spaceCell"]
    expect(init(measure,"four"),("face.horizontalAdvance",("indentation",),"default"))
    ratio=("/","four","TabColumns")
    checked(early(good,ratio)==("validMetric",ratio),"one cell of the measured indentation")
    expect(init(zero,"zero"),("face.horizontalAdvance","48"))
    returned(fallback,("if",("validMetric","zero"),"zero",("face.horizontalAdvance","77")))
    expect(m["get"][12],("=","result.cell",("spaceCell","monoMetrics")))
    accept,value,minimum=strip(unique(m["tabAdvance"])["inner"][0])["inner"]
    expect(accept["inner"][0],("validMetric","cell"))
    checked(accept["inner"][1]["opcode"]==">" and
            strip(accept["inner"][1]["inner"][1])["value"]=="0.25","cell threshold")
    expect(value,("*","TabColumns","cell"))
    checked(strip(minimum)["value"]=="1","positive fallback")
    m0=m['tabWidth']
    checked([expr(n) for n in init(m0[4],"face")["inner"]]==["regular","device"],"actual device")
    expect(init(m0[5],"pitch"),("tabAdvance",("spaceCell","face")))
    expect(init(m0[6],"scale"),("/",("face.fontDpi",),((("construct","QFontMetricsF","regular"),"fontDpi"),)))
    returned(m0[7],("if",("validMetric","scale"),("/","pitch","scale"),"pitch"))
    for branch in m["tabGrid"][1],m["tabGrid"][3]:
        send=branch["inner"][1]
        returned(send["inner"][-1] if send['kind']=='CompoundStmt' else send,
                 ("fields",("tabWidth","font",("this.viewport",)),True))
    stops=m["setTabGrid"]
    returned(unique(init(stops[22],"next")["inner"][-1]["inner"]),
             ("-",("*",("+",("qFloor",("/",("+","x","offset"),"step")),"1"),"step"),"offset"))
    expect(stops[28],("stops.append",("rect",("if",(">=",(("grids.last",),"origin"),"0"),
                       "x","width"),"LeftTab","default")))
    expect(stops[29],("f.setTabPositions","stops"))
    file=m['insertDocument']
    checked(early(file[0],None)==("||",("!",("grant.current",)),("content.isEmpty",)),
            "file dialog cannot retarget an operation")
    expect(init(file[4],"literal"),("this.literalTarget",("this.textCursor",)))
    expect(init(file[6],"fenced"),False)
    loop=file[7]["inner"][1]["inner"][0]["inner"]
    expect(loop[1]["inner"][0]["inner"][-1],((("construct","QStringView","content"),"tokenize"),"10"))
    skip,flag,stop=loop[-1]["inner"]
    expect(skip["inner"][0],("!",(("read","line"),"marker")))
    expect(flag,("=","fenced",True))
    checked(skip["inner"][1]["kind"]=="ContinueStmt" and stop["kind"]=="BreakStmt","first explicit fence")
    fn,switch=file[9]["inner"]
    expect(fn,("fileMode","literal","asSource","html","markdown","fenced"))
    raw,web,rich,md,exit_,text,plain=switch["inner"]
    checked([expr(unique(n["inner"][0]["inner"])) for n in (raw,web,md,text)]==
            ["FileLiteral","FileWeb","FileMarkup","FileText"],"exhaustive file modes")
    returned(raw["inner"][1],("this.pasteLiteral","grant",("this.textCursor",),"content","literal",
             ((("this.textCursor",),"selectionStart"),)))
    expect(web["inner"][1],("mime.setHtml","content"))
    returned(rich,("this.insertClipboard","grant",("&","mime"),"Rich",("fromLocalFile","name")))
    expect(md["inner"][1],("this.pasteText","grant","content",True,"default","default"))
    returned(exit_,None)
    expect(text["inner"][1],("mime.setText","content"))
    returned(plain,("this.insertClipboard","grant",("&","mime"),"Plain",("defaultValue","const QUrl")))
    return PROGRAM%cols


PROGRAM="""From Corelib Require Import Lists.ListDef.
Require Import EditRender.
Require PasteProgram FenceProgram.
Definition columns:nat:=%s.
Fixpoint indentation n:Text:=match n with 0=>[]|S k=>32::indentation k end.
Definition width (measure:Text->nat):=measure (indentation columns).
(* Exact values as numerator, positive denominator. *)
Definition cell measure:=(width measure,columns).
Definition pitch measure:=(columns*fst (cell measure),snd (cell measure)).
Definition nominal measure screen base:=
 (fst (pitch measure)*base,snd (pitch measure)*screen).
Definition stop (origin stride previous:nat):=origin+S previous*stride.
Fixpoint explicit (xs:list Text):=match xs with
 | []=>false | h::t=>match FenceProgram.readFence h with
                    | Some _=>true|None=>explicit t end end.
Definition route raw asSource html md content:=
 PasteProgram.fileMode raw asSource html md (explicit (physical content)).
"""
