"""Lower rule creation, display ownership, caret policy and erasure.
The candidate comes from the cursor block, not from a caller-supplied cut.
The native cursor and property queries remain external observations."""
import json
import re
if __package__:
    from .frames import methods,init,expect,early,returned,checked,expr,strip
    from .viewport import editor_declaration,unique,walk
else:
    from frames import methods,init,expect,early,returned,checked,expr,strip
    from viewport import editor_declaration,unique,walk


def lower_rule(m):
    detect='BlockTrailingHorizontalRulerWidth'
    returned(unique(m['horizontalRule']),('&&',('b.isValid',),((('b.blockFormat',),'hasProperty'),detect)))
    emit,prop,value=expr(unique(m['setHorizontalRule']))
    checked((emit,prop)==('format.setProperty',detect),'rule property')
    ((length,conversion),)=value
    size,unit,width=length
    checked((size,unit,conversion)==('rect','PercentageLength','operator QVariant') and width.isdecimal(),
            'native percentage width')
    item=unique(n for n in walk(m['enter'][0]) if n['kind']=='CaseStmt' and
                any(x.get('referencedDecl',{}).get('name')=='MD_BLOCK_HR' for x in walk(n['inner'][0])))
    _,mark,block,done=item['inner'][1]['inner']
    expect(mark,('setHorizontalRule','f'))
    expect(block,('this.block','f','default'))
    checked(done['kind']=='BreakStmt','one native rule')
    ins=m['insertRule']
    expect(ins[3],('setHorizontalRule','rule'))
    expect(ins[8],('c.setBlockFormat','rule'))
    expect(ins[9],('c.insertBlock','body',('rect',)))
    append=m['append']
    expect(init(append[4],'rule'),('==','kind','Rule'))
    test,body=append[12]['inner']
    expect(test,'rule')
    write,empty,continue_body=body['inner']
    op,dst,literal=strip(write)['inner']
    expect(op,'operator+=')
    expect(dst,'this.result')
    raw=json.loads(strip(literal)['value'])
    checked(early(empty,None)==('inlineText.isEmpty',),'only empty rules end here')
    expect(continue_body,('this.begin','Body','depth','default'))
    source='::'.join(str(c) for c in raw.encode('ascii'))+'::[]'

    guard,loop,_=m['insertionStop']
    checked(early(guard,'c')==('||',('||',('||',('!',('this.body.operator bool',)),('c.isNull',)),
            ('c.hasSelection',)),('!',('horizontalRule',('c.block',)))),'skip only a collapsed rule')
    choice=unique(n for n in walk(loop) if n.get('kind')=='InitListExpr')
    expect(choice,('fields','backward',('!','backward')))
    cursor,skip,missing,land,stop=loop['inner'][-1]['inner']
    expect(init(cursor,'block'),('c.block',))
    move,test=skip['inner']
    expect(unique(move['inner']),('operator=','block',('if','before',('block.previous',),('block.next',))))
    expect(test,('horizontalRule','block'))
    expect(missing['inner'][0],('!',('block.isValid',)))
    checked(missing['inner'][1]['kind']=='ContinueStmt' and stop['kind']=='BreakStmt','first valid neighbour')
    expect(land,('c.setPosition',('+',('block.position',),('if','before',('-',('block.length',),'1'),'0')),'default'))

    here,check,rule,after,at,valid,keep,face,old,lo,hi,bind,begin,remove,fmt,chars,end,undo,prior,focus,layout,show,done=m['eraseAdjacentRule']
    expect(init(here,'here'),('c.block',))
    checked(early(check,False)==('!',('reaches','back',('c.atBlockStart',),('c.atBlockEnd',),
        ('horizontalRule',('here.previous',)),('horizontalRule',('here.next',)))),'directional edge')
    expect(init(rule,'rule'),('if','back',('here.previous',),('here.next',)))
    expect(init(after,'following'),('rule.next',))
    expect(init(at,'at'),('rule.position',))
    doc=('this.document',)
    checked(early(valid,True)==('||',('||',('!',('following.isValid',)),
           ((('construct','QTextCursor','rule'),'currentTable'),)),('!',('owned','at',
           ('-',((doc,'characterCount'),),'1'),('following.position',),('==',('rule.length',),'1'),
           ('operator==',((doc,'characterAt'),'at'),'ParagraphSeparator')))),'bound structural unit')
    expect(init(keep,'survivor'),('following.blockFormat',))
    expect(init(face,'marker'),((('construct','QTextCursor','following'),'blockCharFormat'),))
    expect(init(old,'original'),('c.position',))
    expect(lo,('c.setPosition','at','default'))
    expect(hi,('c.setPosition',('following.position',),'KeepAnchor'))
    expect(init(bind,'intent'),('this.inputRange.bind','c','default'))
    expect(begin,('c.beginEditBlock',))
    expect(remove,('c.removeSelectedText',))
    for branch,read,setter,key in [(fmt,'blockFormat','setBlockFormat','survivor'),
                                    (chars,'blockCharFormat','setBlockCharFormat','marker')]:
        expect(branch['inner'][0],('operator!=',('c.'+read,),key))
        expect(branch['inner'][1],('c.'+setter,key))
    expect(end,('c.endEditBlock',))
    expect(undo,('this.history.setUndoSelection','original','original','default'))
    expect(prior['inner'][0],('!','back'))
    expect(prior['inner'][1],('c.setPosition','original','default'))
    expect(focus,('this.placeLineCaret',('this.surface.insertionStop','c','back')))
    expect(layout,('this.finishLayout',))
    expect(show,('this.ensureCursorVisible',))
    returned(done,True)
    return """
From Corelib Require Import Lists.ListDef.
Require Import EditRender BreakProgram.
Definition ruleText : Text := %s.
Definition widthPercent := %s.
Definition preserve {A:Type} (diff:bool) (observed saved:A) := if diff then saved else observed.
Definition adjacent back atStart atEnd beforeRule afterRule size left right
 (following:nat->nat) (valid table blank separator:nat->bool) :=
 if reaches back atStart atEnd beforeRule afterRule then
   let p:=if back then left else right in
   if andb (andb (valid p) (negb (table p))) (owned p size (following p) (blank p) (separator p))
   then Erase p (following p) else Hold
 else Pass.
Definition dispatch blocked special fallback :=
 if blocked:bool then Pass else match special with Pass=>fallback | _=>special end.
Fixpoint seek (neighbours:list (bool*nat*nat)) (back:bool) :=
 match neighbours with
 | []=>None
 | (isRule,p,n)::t=>if isRule then seek t back else Some (p+if back then n-1 else 0) end.
Definition insertion back left right :=
 let attempt b:=seek (if b:bool then left else right) b in
 match attempt back with None=>attempt (negb back) | Some p=>Some p end.
""" % (source,width)


def extract_rule(translate,path):
    m=methods("editor/writingpage.h","WritingPage",{"eraseAdjacentRule":2})
    m.update(methods("editor/editor.h","Rendering::Viewpoint",{"insertionStop":2}))
    m.update(methods("editor/editor.h","Editor",{"insertRule":1}))
    m.update(methods("document/markdownreader.cpp","Markdown::(anonymous namespace)::Reader",{"enter":2}))
    m.update(methods("document/markdownblocks.h","Markdown::BlockWriter",{"append":2}))
    for name in ('setHorizontalRule','horizontalRule'):
        m[name]=editor_declaration('../document/markdown.h','Markdown::'+name,'FunctionDecl',name,
                                   definition=True)['inner'][-1]['inner']
    return re.sub(r'\bend\b','atEnd',translate(path,'RuleKernel'))+lower_rule(m)
