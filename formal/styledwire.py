"""Lower literal boundaries and the order in which HTML attributes and
inline children are emitted. Keep CSS composition separate from escaping."""
import json
if __package__:
    from .viewport import editor_declaration,expr,strip,unique,checked
    from .frames import expect,init,returned
else:
    from viewport import editor_declaration,expr,strip,unique,checked
    from frames import expect,init,returned


def parts(node):
    n=strip(node)
    if n['kind']=='StringLiteral':
        return ['('+'::'.join(str(c) for c in json.loads(n['value']).encode('ascii'))+'::[])']
    if n['kind']=='CXXOperatorCallExpr' and expr(n['inner'][0])=='operator+':
        return parts(n['inner'][1])+parts(n['inner'][2])
    return [expr(n)]


def addition(node):
    add,to,v=strip(node)['inner']
    expect(add,'operator+=')
    expect(to,'tag')
    return parts(v)


def lower(m):
    result,loop,done=m['declarations']
    expect(init(result,'result'),('defaultValue','QString'))
    expect(loop['inner'][1]['inner'][0]['inner'][-1],'css')
    valid,pad,field=loop['inner'][-1]['inner']
    expect(valid['inner'][0],('!',('closedCss','field')))
    checked(valid['inner'][1]['kind']=='ContinueStmt','skip only malformed fields')
    expect(pad['inner'][0],('!',('result.isEmpty',)))
    expect(pad['inner'][1],('operator+=','result','59'))
    expect(field,('operator+=','result','field'))
    returned(done,'result')
    returned(unique(m['styleAttribute']),('attribute',('declarations','css'),True,False))
    cond,content,wire=strip(unique(m['styleSpan'])['inner'][0])['inner']
    expect(cond,('css.isEmpty',))
    expect(content,'content')
    span,style,mid,body,stop=parts(wire)
    checked((style,body)==(('styleAttribute','css'),'content'),'span composition')
    html=m['spanContent'][23]['inner']
    expect(html[0],'htmlOnly')
    text,_,tag,title,append,clear,done=html[1]['inner']
    expect(init(text,'text'),('encode','payload'))
    anchor,href,quote=parts(init(tag,'tag'))
    expect(title['inner'][0],('!',((('f.toolTip',),'isEmpty'),)))
    cap,caption,end=addition(title['inner'][1])
    sheet,attr,edge,label,last=addition(append)
    checked((href,caption)==(('attribute',('f.anchorHref',),False,False),
        ('attribute',('f.toolTip',),True,False)),'encode raw link attributes')
    checked((quote,attr,edge,label)==(end,style,mid,'text'),'attribute closure and label order')
    expect(clear,('css.clear',))
    returned(done,'tag')
    _,record,tail,_,_,loop,ret=m['cssFields']
    expect(record,('scanCss','value','separator',('&','cuts')))
    expect(tail,('cuts.append',('value.size',)))
    item,append,step=loop['inner'][-1]['inner']
    expect(init(item,'field'),((('value.sliced','start',('-','stop','start')),'trimmed'),))
    expect(append['inner'][0],('!',('field.isEmpty',)))
    expect(append['inner'][1],('fields.append',('field.toString',)))
    expect(step,('=','start',('+','stop','1')))
    returned(ret,'fields')
    return f"""From Corelib Require Import Lists.ListDef.
Require Import EditRender LinkWireProgram AuthoringProgram ScopeNative.
Fixpoint appendCss (acc:Text) (fields:list Text):Text :=
 match fields with
 | []=>acc
 | s::tail=>let prefix:=match acc with []=>[] | _=>acc++[59] end in
   appendCss (if closedCss s then prefix++s else acc) tail end.
Definition declarations fields:=appendCss [] fields.
Definition cssValue css:=attribute true false css.
Definition spanOpen css:={span}++cssValue css++{mid}.
Definition spanEnd:={stop}.
Definition captionPart title:=match title with []=>[] | _=>{cap}++attribute true false title++{end} end.
Definition anchorOpen url title css:=
 {anchor}++attribute false false url++{quote}++captionPart title++{sheet}++cssValue css++{edge}.
Definition anchorEnd:={last}.
Definition styledAnchor url title css s:=anchorOpen url title css++writeLabel s++anchorEnd.
"""


def extract_styled_wire():
    m={}
    for name in ['declarations','styleAttribute','styleSpan','spanContent','cssFields']:
        file='cssbalance.h' if name=='cssFields' else 'markdown.h'
        m[name]=editor_declaration('../document/'+file,'Markdown::'+name,'FunctionDecl',name,
                                   definition=True)['inner'][-1]['inner']
    return lower(m)
