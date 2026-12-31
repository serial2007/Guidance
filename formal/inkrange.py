"""Formatting::selectedFragments to appendTextFormats and applyFormats.
A slice is the document-coordinate output of Logical::Selection::project.
The face produced by the caller is opaque. No layout geometry participates.
"""
if __package__:
    from .frames import ROOT, methods, expect, init, checked, early, expr, strip
else:
    from frames import ROOT, methods, expect, init, checked, early, expr, strip


def lower_ranges(m):
    _,cursor,property_,_,_,_,update=m['applyColor']
    expect(init(cursor,'c'),('this.decorationRange','Ink'))
    expect(init(property_,'property'),('if','highlight','BackgroundBrush','ForegroundBrush'))
    call,c,_,effect=strip(update)['inner']
    expect(call,'this.changeRange')
    expect(c,'c')
    expect(effect,'Ink')
    _,selection,_,_,_=m['selectedFragments']
    visit,action=strip(selection)['inner']
    end=visit["range"]["end"]
    text=(ROOT/"src/editor/formatting.h").read_bytes()
    checked(visit["kind"]=="UnresolvedMemberExpr" and
            text[end["offset"]:end["offset"]+end["tokLen"]]==b"visit","selection visitor")
    expect(visit['inner'][0],('construct','Logical::Selection','c'))
    repair,code,protected,_,empty,span,loop=action['inner'][-1]['inner']
    checked(early(repair,None)==('sourceLine','b'),'repair bypass')
    expect(init(code,'fence'),('code','b'))
    checked(early(protected,None)==('&&','fence',('!','fences')),'code bypass')
    checked(early(empty,None)==('slice.text.empty',),'empty slice')
    src,start,end=span['inner'][0]['inner']
    expect(src,'slice.text')
    checked((start['name'],end['name'])==('start','end'),'half-open slice')
    it,_,guard,inc,body=loop['inner']
    expect(init(it,'i'),('b.begin',))
    expect(guard,('!',('i.atEnd',)))
    expect(inc,('operator++','i'))
    frag,face,skip,limits,empty,emit=body['inner']
    expect(init(frag,'frag'),('i.fragment',))
    expect(init(face,'f'),('frag.charFormat',))
    expect(skip['inner'][0],('!',('acceptsEffect','f','fence','effect')))
    checked(skip['inner'][1]['kind']==empty['inner'][1]['kind']=='ContinueStmt','skip empty or protected')
    interval={'start':'lo','end':'hi',('frag.position',):'base',('frag.length',):'count'}
    def term(e):
        if e in interval:
            return interval[e]
        op,left,right=e
        return '(%s %s %s)' % ({'qMin':'Nat.min','qMax':'Nat.max','+':'Nat.add'}[op],term(left),term(right))
    left,right=limits['inner']
    checked((left['name'],right['name'])==('from','to'),'interval endpoints')
    expect(empty['inner'][0],('>=','from','to'))
    expect(emit,('visit','from','to','frag','fence'))
    _,_,_,_,_,select,commit=m['changeSelectionIn']
    fn,c,each,kind,_=select['inner']
    expect(fn,'selectedFragments')
    expect(c,'c')
    expect(kind,'effect')
    before,after,submit=each['inner'][-1]['inner']
    expect(init(before,'before'),('frag.charFormat',))
    expect(init(after,'f'),('operator()','changed','before','fence'))
    expect(submit['inner'][0],('operator!=','f','before'))
    expect(submit['inner'][1],('appendTextFormats','runs','fonts','frag','from','to','f'))
    expect(commit,('applyFormats','c','runs','markers'))
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender Native StringEditor ScriptFaceProgram.
Definition beginInk (lo base:nat) := %s.
Definition endInk (hi base count:nat) := %s.
Definition inkVisit lo hi base count (accepted:bool) :=
 let a:=beginInk lo base in let z:=endInk hi base count in
 if accepted then if Nat.ltb a z then Some (a,z) else None else None.
Definition inkChanges d lo hi base count accepted frag face :=
 match inkVisit lo hi base count accepted with
 | Some (a,z)=>if formatEqual face (fragmentFormat frag) then [] else
    formatChanges d frag (Offset a) (Offset z) face
 | None=>[] end.
""" % (term(expr(left['inner'][-1])),term(expr(right['inner'][-1])))


def extract_ink():
    return lower_ranges(methods('editor/editor.h','Formatting',
                        {'selectedFragments':4,'changeSelectionIn':3,'applyColor':3}))
