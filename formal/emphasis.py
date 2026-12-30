"""Extract Markdown::InlineWriter -> codeSpan -> wrapEmphasis.
No UI state, font resolver or Qt serialization oracle is needed to
prove injectivity of the emitted delimiters. Code text starts and
ends in a backtick, so trimmed() selects that entire string.
"""
if __package__:
    from .viewport import editor_declaration, checked, expr, walk, unique
    from .frames import methods, init, expect, returned, early
    from .cellspelling import writers
else:
    from viewport import editor_declaration, checked, expr, walk, unique
    from frames import methods, init, expect, returned, early
    from cellspelling import writers


def strings(x):
    return [n["value"] for n in walk(x) if n["kind"]=="StringLiteral"]


def check(m):
    writers(m)
    flags={v["name"]:unique([x["value"] for x in walk(v) if x["kind"]=="IntegerLiteral"])
           for v in walk(m["enum"]) if v["kind"]=="EnumConstantDecl"}
    checked(flags=={"Bold":"1","Italic":"2","Strike":"4"},"distinct flag bits")
    returned(unique(m["emphasis"]),("|",("|",
             ("if",("&&",("!","this.heading"),(">=",("f.fontWeight",),"Bold")),"Bold","0"),
             ("if",("f.fontItalic",),"Italic","0")),("if",("f.fontStrikeOut",),"Strike","0")))
    first,loop,pad,result=m["codeSpan"]
    checked(strings(init(first,"fence"))==['"`"'],"nonempty code boundary")
    expect(loop["inner"][0],("text.contains","fence","default"))
    expect(loop["inner"][1],("operator+=","fence","96"))
    expect(pad["inner"][1],("operator=","text",("operator+",("operator+","32","text"),"32")))
    returned(result,("operator+",("operator+","fence","text"),"fence"))
    inner,skip,start,stars,strike,output,reserve,prefix,suffix,done=m["wrap"]
    view=("construct","QStringView","text")
    expect(init(inner,"inner"),((view,"trimmed"),))
    checked(early(skip,"text")==("||",("inner.isEmpty",),
            ("&&",("&&",("!","bold"),("!","italic")),("!","strike"))),"only unmarked or empty returns unchanged")
    expect(init(start,"start"),("-",("inner.data",),("text.constData",)))
    count,star=init(stars,"stars")["inner"]
    expect(count,("+",("if","bold","2","0"),("construct","int","italic")))
    expect(star,"42")
    choice=unique(x for x in walk(init(strike,"deletion")) if x["kind"]=="ConditionalOperator")
    expect(choice["inner"][0],"strike")
    checked(strings(choice)==['"~~"','""'],"strike pair")
    expect(init(output,"result"),("defaultValue","QString"))
    def append(dst,part): return ((dst,"append"),part)
    left=("result.append",((view,"left"),"start"))
    right=((view,"mid"),("+","start",("inner.size",)),"default")
    expect(prefix,append(append(append(left,"deletion"),"stars"),"inner"))
    expect(suffix,append(append(("result.append","stars"),"deletion"),right))
    returned(done,"result")


def extract_emphasis():
    file="../document/markdownwriter.cpp"
    m=methods("document/markdownwriter.cpp","Markdown::(anonymous namespace)::InlineWriter",
              {"render":2,"emphasis":1})
    m["enum"]=editor_declaration("../document/markdown.h","Markdown::EmphasisRun","CXXRecordDecl","EmphasisRun")
    for f,header,ns,name in [("wrap","../document/markdown.h","Markdown::","wrapEmphasis"),
                           ("codeSpan",file,"Markdown::(anonymous namespace)::","codeSpan")]:
        m[f]=editor_declaration(header,ns+name,"FunctionDecl",name,definition=True)["inner"][-1]["inner"]
    check(m)
    return program


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender FenceLexer.
Record Marks := marks { bold:bool; italic:bool; strike:bool }.
Definition applied heading heavy slanted deleted :=
  marks (andb (negb heading) heavy) slanted deleted.
Definition bits m :=
  (if bold m then 1 else 0)+(if italic m then 2 else 0)+(if strike m then 4 else 0).
Definition stars m := copies ((if bold m then 2 else 0)+(if italic m then 1 else 0)) 42.
Definition deletion m := if strike m then (126::126::[]) else [].
Definition wrap m (s:Text) := deletion m++stars m++s++stars m++deletion m.
Definition codeSpan extra (padded:Text) := copies (S extra) 96++padded++copies (S extra) 96.
Definition inlineCode m extra padded := wrap m (codeSpan extra padded).
"""
