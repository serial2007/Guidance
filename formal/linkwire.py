"""Lower the attribute encoder. One entity per quoted input unit. The
decimal emission loop is shared with ImageLabelProgram.printDigits."""
import json

if __package__:
    from .frames import methods, expect, init, checked, returned, strip
    from .viewport import editor_declaration, walk
else:
    from frames import methods, expect, init, checked, returned, strip
    from viewport import editor_declaration, walk


def wire(literal):
    n,=[x for x in walk(literal) if x['kind']=='StringLiteral']
    text=json.loads(n['value'].removeprefix('u'))
    return '('+'::'.join(str(ch) for ch in text.encode('ascii'))+'::[])'


def wrap(node,destination,expected):
    op,dst,body=strip(node)['inner']
    expect(op,'operator+=')
    expect(dst,destination)
    plus,start,close=strip(body)['inner']
    expect(plus,'operator+')
    plus,opening,term=strip(start)['inner']
    expect(plus,'operator+')
    expect(term,expected)
    return wire(opening),wire(close)


def lower_attribute(m):
    out,reserve,each,result=m['attribute']
    expect(init(out,'out'),('defaultValue','QString'))
    expect(reserve,('out.reserve',('value.size',)))
    checked(each['kind']=='CXXForRangeStmt','one pass over source')
    _,source,begin,_,_,_,unit,body=each['inner']
    expect(source['inner'][0]['inner'][-1],'value')
    expect(init(unit,'ch'),('*',begin['inner'][0]['name']))
    code,branch=body['inner']
    expect(init(code,'c'),('ch.unicode',))
    guard,encoded,plain=branch['inner']
    expect(guard,('quoteAttribute','c','title','metadata'))
    expect(plain,('operator+=','out','ch'))
    prefix,end=wrap(encoded,'out',('digits','c'))
    returned(result,'out')
    path,title,result=m['linkTarget']
    choice=init(path,'target')
    checked(choice['kind']=='ConditionalOperator','empty destination')
    guard,empty,nonempty=choice['inner']
    expect(guard,('path.isEmpty',))
    expect(nonempty,('attribute','path',False,False))
    expect(title['inner'][0],('!',('title.isEmpty',)))
    opening,close=wrap(title['inner'][1],'target',('attribute','title',True,'metadata'))
    returned(result,'target')
    return f"""From Corelib Require Import Lists.ListDef.
Require Import EditRender ImageLabelProgram.
Definition attrUnit title metadata c : Text :=
 if quoteAttribute c title metadata then
   match printDigits 5 c [] with
   | None=>[] | Some ds=>{prefix}++ds++{end} end
 else [c].
Definition attribute title metadata s := flat_map (attrUnit title metadata) s.
Definition pathWire path :=
 match path with []=>{wire(empty)} | _=>attribute false false path end.
Definition linkTarget path title metadata :=
 pathWire path++match title with []=>[] | _=>{opening}++attribute true metadata title++{close} end.
"""


def extract_attributes(translate,path):
    m=methods('document/linktext.h','Markdown::LinkText',{'attribute':3})
    m['linkTarget']=editor_declaration('../document/markdownwriter.cpp',
        'Markdown::(anonymous namespace)::linkTarget','FunctionDecl','linkTarget',definition=True)['inner'][-1]['inner']
    return translate(path,'LinkKernel')+lower_attribute(m)
