"""Lower the Markdown anchor boundary, including an empty destination."""
import json
if __package__:
    from .frames import methods, expect, init, early, returned, checked, strip, expr
    from .viewport import editor_declaration, lower
else:
    from frames import methods, expect, init, early, returned, checked, strip, expr
    from viewport import editor_declaration, lower


def literal(node):
    raw=strip(node)
    checked(raw['kind']=='StringLiteral','literal delimiter')
    return '('+'::'.join(str(x) for x in json.loads(raw['value']).encode('ascii'))+'::[])'


def anchor_program(m):
    returned(m['output'][0],('if','this.inLink','this.label','this.result'))
    predicate=lower(expr(m['linked'][0]['inner'][0]),{
        ((('f.anchorHref',),'isEmpty'),):'empty', ('f.isAnchor',):'anchor',
        ('f.hasProperty','AnchorHref'):'specified'})
    active,next_,title,guard,_,flush,state,url,tip=m['link']
    expect(init(active,'active'),('linked','face'))
    expect(init(next_,'next'),('face.anchorHref',))
    expect(init(title,'tooltip'),('face.toolTip',))
    same=lower(early(guard,None),{
        ('==','this.inLink','active'):'(if current then active else negb active)',
        'active':'active',('operator==','this.href','next'):'samePath',
        ('operator==','this.title','tooltip'):'sameTitle'})
    expect(state,('=','this.inLink','active'))
    expect(url,('operator=','this.href','next'))
    expect(tip,('operator=','this.title','tooltip'))
    enabled,body=flush['inner']
    expect(enabled,'this.inLink')
    edge,append,clear=body['inner']
    expect(edge['inner'][0],('this.result.endsWith','33','default'))
    op,dst,sep=strip(edge['inner'][1])['inner']
    expect(op,'operator+=')
    expect(dst,'this.result')
    expect(clear,('this.label.clear',))
    op,dst,cat=strip(append)['inner']
    expect(op,'operator+=')
    expect(dst,'this.result')
    def split(n):
        fn,a,b=strip(n)['inner']
        expect(fn,'operator+')
        return a,b
    first,end=split(cat)
    before,target=split(first)
    initial,between=split(before)
    opening,label=split(initial)
    expect(label,'this.label')
    expect(target,('linkTarget','this.href','this.title','default'))
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender SourceLex LinkWireProgram.
Definition linked (empty anchor specified:bool) := %s.
Definition unchanged (current active samePath sameTitle:bool) := %s.
Definition wrapLink label path title :=
 %s++label++%s++linkTarget path title false++%s.
Definition attachLink prior label path title :=
 prior++(if headIs (Nat.eqb 33) (reverseText prior) then %s else [])++wrapLink label path title.
""" % (predicate,same,literal(opening),literal(between),literal(end),literal(sep))


def extract_anchor():
    m=methods('document/markdownwriter.cpp','Markdown::(anonymous namespace)::InlineWriter',{'link':1,'output':0})
    m['linked']=editor_declaration('../document/markdown.h','Markdown::linked','FunctionDecl',
                                  'linked',definition=True)['inner'][-1]['inner']
    return anchor_program(m)


def lower_guards(formula,code):
    # For the linked branch, the path-independent guard and other
    # container checks may require additional quoting. Preserve every
    # relevant disjunct, including the exact order and character values.
    def disjuncts(n):
        if n.get('opcode')=='||':
            a,b=n['inner']
            return disjuncts(a)+[b]
        return [n]

    def member(term,name):
        if term[0]=='||':
            return '(orb '+member(term[1],name)+' '+member(term[2],name)+')'
        checked(len(term)==3 and term[0]==name+'.contains' and term[2]=='default'
                and term[1].isdecimal(), 'literal structural unit')
        return '(any (Nat.eqb '+term[1]+') s)'

    def guards(fn,name,count):
        tests=disjuncts(strip(fn['inner'][0]))
        checked(len(tests)==count,'guard count')
        op,enabled,tests_=expr(tests[-1])
        checked((op,enabled)==('&&','label'),'in label')
        return member(tests_,name),tests

    math,terms=guards(formula,'source',10)
    literal,_=guards(code,'text',10)
    physical=[member(expr(t),'source') for t in terms[3:6]]
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender SourceLex.
Definition codeInLabel (extra:bool) (s:Text) := orb extra %s.
Definition mathInLabel (extra:bool) (s:Text) :=
 orb (orb (orb (orb extra %s) %s) %s) %s.
""" % (literal,*physical,math)


def extract_anchor_guard():
    formula=methods('document/formulasource.h','Formula::Payload',{'needsProtection':3})
    code=methods('document/inlinecode.h','Markdown::InlineCode',{'needsProtection':3})
    return lower_guards(formula['needsProtection'][0],code['needsProtection'][0])
