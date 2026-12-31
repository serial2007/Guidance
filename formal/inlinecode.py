"""Lower the inline writer and the single, deferred decode at MD_SPAN_CODE.
Cell/link hazards can additionally force protection, never suppress it.
The same theorem holds for either value of this extra observation."""
import json
if __package__:
    from .frames import methods,expect,init,returned,early,checked,expr,strip
    from .viewport import editor_declaration,walk
else:
    from frames import methods,expect,init,returned,early,checked,expr,strip
    from viewport import editor_declaration,walk


def encoded(n):
    literal,=[x['value'] for x in walk(n) if x.get('kind')=='StringLiteral']
    return '('+'::'.join(str(c) for c in json.loads(literal.removeprefix('u')).encode('ascii'))+'::[])'


def lower(m,marker):
    returned(m['protectedBody'][0],('&&',('&&',('>',('value.size',),('prefix.size',)),
             ('value.startsWith','prefix','default')),('value.endsWith','58')))
    returned(m['padded'][0],('&&',('&&',('text.startsWith','32'),('text.endsWith','32')),
             ('!=',('text.count','32','default'),('text.size',))))
    returned(m['joins'][0],('&&',('before.endsWith','96'),('after.startsWith','96')))
    condition=strip(m['needsProtection'][0]['inner'][0])
    for _ in range(6):
        checked(condition['opcode']=='||','additional quoting hazard')
        condition=strip(condition['inner'][0])
    checked(condition['opcode']=='||','line break')
    expect(condition['inner'][1],('text.contains','10','default'))
    empty,twice=condition['inner'][0]['inner']
    expect(empty,('||',('text.isEmpty',),('text.startsWith','prefix','default')))
    name,token,default=strip(twice)['inner']
    expect(name,'text.contains')
    checked(encoded(token)=='(96::96::[])','block fence threshold')
    protect,fence,pad,wire=m['write']
    expect(protect['inner'][0],('needsProtection','text','cell','label'))
    expect(protect['inner'][1],('operator=','text',('operator+',('operator+',('prefix.toString',),
                  ('attribute','text',False,False)),'58')))
    guard,two,one=init(fence,'fence')['inner']
    expect(guard,('text.contains','96','default'))
    expect(pad['inner'][0],('||',('||',('text.startsWith','96','default'),('text.endsWith','96','default')),
                            ('padded','text')))
    expect(pad['inner'][1],('operator=','text',('operator+',('operator+','32','text'),'32')))
    returned(wire,('operator+',('operator+','fence','text'),'fence'))
    decode,raw=m['read']
    checked(early(decode,('decodeEntities',((('body.sliced',('prefix.size',)),'chopped'),'1')))==
            ('protectedBody','body'),'only the protected channel decodes entities')
    returned(raw,('body.toString',))
    # The image branch keeps priority over a code span inside alt text.
    image,_,code=m['text'][2]['inner']
    expect(image,'this.imageDepth')
    expect(code['inner'][0],('this.inlineCode.operator bool',))
    expect(code['inner'][1]['inner'][0],('operator+=',('operator*','this.inlineCode'),'value'))
    event,body=m['close'][0]['inner']
    expect(event,('&&',('==','type','MD_SPAN_CODE'),('this.inlineCode.operator bool',)))
    insert,reset=body['inner']
    expect(insert,('this.cursor.insertText',('read',('operator*','this.inlineCode')),'this.face'))
    expect(reset,('this.inlineCode.reset',))
    return program % (encoded(marker),encoded(two),encoded(one))


def extract_inline_code():
    m=methods('document/inlinecode.h','Markdown::InlineCode',
        {'protectedBody':1,'needsProtection':3,'padded':1,'read':1,'write':3,'joins':2})
    m.update(methods('document/markdownreader.cpp','Markdown::(anonymous namespace)::Reader',{'close':1,'text':2}))
    marker=editor_declaration('../document/inlinecode.h','Markdown::InlineCode::prefix','VarDecl','prefix')
    return lower(m,marker)


program="""From Corelib Require Import Lists.ListDef.
Require Import EditRender SourceLex LinkWireProgram.
Definition codePrefix:Text:=%s.
Fixpoint adjacentTicks (s:Text) :=
 match s with []=>false | x::t=>
  orb (andb (Nat.eqb x 96) (headIs (Nat.eqb 96) t)) (adjacentTicks t) end.
Definition protectCode more s :=
 orb (orb (orb (orb (isEmpty s) (starts codePrefix s)) (adjacentTicks s))
          (any (Nat.eqb 10) s)) more.
Definition payload more s :=
 if protectCode more s then codePrefix++attribute false false s++[58] else s.
Definition edges unit_ s :=
 andb (headIs (Nat.eqb unit_) s) (headIs (Nat.eqb unit_) (reverseText s)).
Definition padded s := andb (edges 32 s) (any (fun x=>negb (Nat.eqb x 32)) s).
Definition padding s :=
 orb (orb (headIs (Nat.eqb 96) s) (headIs (Nat.eqb 96) (reverseText s))) (padded s).
Definition insideCode s := if padding s then 32::s++[32] else s.
Definition fence s :Text := if any (Nat.eqb 96) s then %s else %s.
Definition writeCode more source :=
 let s:=payload more source in fence s++insideCode s++fence s.
Definition joins l r := andb (headIs (Nat.eqb 96) (reverseText l)) (headIs (Nat.eqb 96) r).
"""
