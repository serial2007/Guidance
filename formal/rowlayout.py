"""Lower the integer portion of visual-row placement. The observation
boundary is at the Qt measurements (including fitted object envelopes)
and at the rounded percentage advance. Emit the unbounded requested
geometry independently of the clamped fields installed on QTextBlock.
"""
if __package__:
    from .frames import init, expect, expr, checked, strip, unique
    from .viewport import editor_declaration, walk
else:
    from frames import init, expect, expr, checked, strip, unique
    from viewport import editor_declaration, walk


def extract_row_layout():
    def read(path, ns, name, kind="FunctionDecl"):
        return editor_declaration(path,ns+"::"+name,kind,name,definition=kind!="FunctionTemplateDecl")
    source="../document/ruby.cpp"
    return lower(read(source,"Ruby","arrange"),
                 read(source,"Ruby::Envelope","include","CXXMethodDecl"),
                 read("viewportflow.h","Rendering","alignGrid"),
                 read(source,"Ruby","visitReadings","FunctionTemplateDecl"))


def term(v,env):
    if v in env:
        return env[v]
    if isinstance(v,str):
        checked(v.isdecimal(),v)
        return v
    op,*args=v
    if op=="construct" and args[0] in ("quint64","int"):
        return term(args[1],env)
    if op=="bounded":
        # Request the full extent. Check the installed value as a separate
        # observation. Lost pixels through a clamp cannot compare equal.
        return term(unique(args),env)
    name={"qMax":"Nat.max","+":"Nat.add","-":"Nat.sub",
          "lower":"TypographyProgram.lower","upper":"TypographyProgram.upper",
          "extent":"TypographyProgram.extent"}[op]
    return "("+name+" "+" ".join(term(a,env) for a in args)+")"


def lower(arrange,include,align,visit):
    def loop(s):
        checked(s["kind"]=="ForStmt","visual row walk")
        return s["inner"][-1]["inner"]
    def callback(s):
        return unique(k for k in walk(s) if k.get("kind")=="LambdaExpr")["inner"][-1]["inner"]
    def rhs(n,field):
        op,dest,value=expr(n)
        checked(op=="=" and dest==field,field)
        return value
    up,down=include["inner"][-1]["inner"]
    bindings={"this.above":"a","this.below":"b","ascent":"x","descent":"z"}
    code={"UP":term(rhs(up,"this.above"),bindings),"DOWN":term(rhs(down,"this.below"),bindings)}
    b=loop(arrange["inner"][-1]["inner"][5])
    expect(init(b[6],"count"),("layout.lineCount",))
    text=loop(callback(b[11])[-1])[-1]["inner"][-1]["inner"]
    call,group=text[-2:]
    method,asc,desc=expr(call)
    checked(method=="bounds.include","shared text envelope")
    fonts={"font.height":"h","font.ascent":"a","font.descent":"d"}
    code.update(TEXTUP=term(asc,fonts),TEXTDOWN=term(desc,fonts))
    expect(group["inner"][1]["inner"][-1],("=","baseAscent",("qMax","baseAscent","font.ascent")))
    expect(b[12]["inner"][0],"annotated")
    _,g,ascent,descent=callback(b[12])
    expect(init(g,"group"),("operator[]",(("operator[]","limits",("line.lineNumber",)),"groups"),
                            ((("run.format.property","Group"),"toULongLong"),"default")))
    reading={"group.ascent":"a","group.descent":"b",("qCeil",("rt.ascent",)):"x",
             ("qCeil",("rt.descent",)):"z"}
    code.update(READUP=term(rhs(ascent,"group.ascent"),reading),
                READDOWN=term(rhs(descent,"group.descent"),reading))
    expect(init(b[13],"y"),"0")
    i,_,test,step,_=b[14]["inner"]
    expect(init(i,"i"),"0")
    expect(test,("<","i","count"))
    expect(step,("++","i"))
    row,bounds,groups,obj,natural,height,top,baseline,advance=loop(b[14])
    expect(init(row,"row"),("operator[]","grid","i"))
    expect(init(bounds,"bounds"),("operator[]","limits","i"))
    box,size,skip,high,add,rise=loop(groups)
    expect(init(box,"group"),("item.value",))
    expect(skip["inner"][0],("!","height"))
    checked(skip["inner"][1]["kind"]=="ContinueStmt","empty group")
    expect(add,("bounds.include","above","0"))
    send,key,offset=expr(rise)
    checked((send,key)==("row.readingOffsets.insert",("item.key",)),"same group")
    names={"group.ascent":"a","group.descent":"d","group.base":"base","height":"h","above":"above"}
    code.update(SIZE=term(expr(init(size,"height")),names),HIGH=term(expr(init(high,"above")),names),
                RISE=term(offset,names))
    # The signed, rounded object result is an observation. Keep the
    # zero-text translation distinct from adding another font to the row.
    expect(obj["inner"][0],("||","bounds.object",("&&",("!","bounds.above"),("!","bounds.below"))))
    special=obj["inner"][1]["inner"]
    expect(special[-1]["inner"][0],"emptyText")
    expect(special[-1]["inner"][1]["inner"][-1],
           ("=","bounds.below",("qMax",("qCeil",("line.descent",)),("-","total","bounds.above"))))
    fields={"bounds.above":"a","bounds.below":"d","row.height":"h","y":"y",
            ("lineAdvance","natural","percent"):"scaled"}
    code.update(NATURAL=term(expr(init(natural,"natural")),fields),
                HEIGHT=term(rhs(height,"row.height"),fields),TOP=term(rhs(top,"row.top"),fields),
                BASE=term(rhs(baseline,"row.baseline"),fields),NEXT=term(rhs(advance,"y"),fields))
    expect(b[17],("f.setProperty","Rows",("fromValue","grid")))
    _,y,apply,_=loop(align["inner"][-1]["inner"][-1])
    target=expr(init(y,"y"))
    checked(target[:3]==("if",("==",("grid.size",),("layout.lineCount",)),(("grid.at","i"),"baseline")),
            "installed row used only for exact shape")
    fn,arg=strip(apply)["inner"]
    expect(fn,"line.setPosition")
    expect(strip(arg)["inner"][-1],("-","y",("line.ascent",)))
    fn=unique(k for k in visit["inner"] if k["kind"]=="FunctionDecl" and
              not any(c["kind"]=="TemplateArgument" for c in k["inner"]))
    paint=callback(fn["inner"][-1])
    expect(init(paint[3],"row"),("line.lineNumber",))
    lookup=expr(init(paint[4],"rise"))
    checked(lookup[:3]==("if",("<","row",("grid.size",)),
         (((("operator[]","grid","row"),"readingOffsets"),"value"),((("f.property","Group"),"toULongLong"),"default"))),
         "read the matching offset")
    checked(expr(init(paint[5],"baseline"))[-1][-1]==("-",
            ("+",("line.y",),("line.ascent",)),"rise"),"aligned ruby baseline")
    expect(strip(init(paint[6],"bounds"))["inner"][0],("operator-","baseline",("rect","0",("rt.ascent",))))
    return PROGRAM.format(**code)


PROGRAM="""From Corelib Require Import Lists.ListDef.
Require TypographyProgram.
Definition Box:=(nat*nat)%type.
Definition include (p q:Box):Box:=
 let '(a,b):=p in let '(x,z):=q in ({UP},{DOWN}).
Definition mergeReading (p q:Box):Box:=
 let '(a,b):=p in let '(x,z):=q in ({READUP},{READDOWN}).
Definition text h a d:Box:=({TEXTUP},{TEXTDOWN}).
Definition groupHeight a d:={SIZE}.
Definition high base h:={HIGH}.
Definition rise above a:={RISE}.
Definition natural a d:={NATURAL}.
Definition height a d scaled:={HEIGHT}.
Definition place y a h:=({TOP},{BASE},{NEXT}).
"""
