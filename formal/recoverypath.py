"""Lower the object-slot projection and the selected live fragment fallback.

The Qt formats and rendering of a clipped fragment sequence are observations.
The extraction fixes exactly which slice and which formats reach that writer.
"""
if __package__:
    from .frames import methods, init, checked, returned, expect, early, arrow, expr
    from .viewport import editor_declaration, walk, unique
else:
    from frames import methods, init, checked, returned, expect, early, arrow, expr
    from viewport import editor_declaration, walk, unique


def slots(m):
    expect(m["bind"][7],("this.bindObjects","doc","body"))
    expect(m["bindObjects"][0],("this.objects.clear",))
    s=m["sameObject"]
    expect(init(s[0],"expected"),("this.objects.constFind","at"))
    absent=("operator==","expected",("this.objects.cend",))
    checked(early(s[4],absent)==("&&",("!","formula"),("!","image")),"literal marker")
    checked(early(s[5],False)==absent,"missing old object")
    def same(key):
        return ("operator==","actual."+key,arrow("expected",key))
    returned(s[8],("occupied",True,True,("==","actual.formula",arrow("expected","formula")),
             ("&&",("&&",("&&",same("payload"),same("alt")),same("title")),same("placement")),
             ("==","actual.display",arrow("expected","display"))))
    s=m["documentCursorMap"]
    expect(s[2],("operator=","out.plain","this.bodyBaseline.visible.text"))
    expect(s[4],("operator=","out.sourceStart",("rect",("out.plain.size",),("-","1"))))
    expect(init(s[6],"marker"),"ObjectReplacementCharacter")
    expect(init(s[7],"paired"),("==",("base.plain.count","marker","default"),("out.plain.count","marker","default")))
    checked([(v["name"],expr(v["inner"][0])) for v in s[8]["inner"]]==[("x","0"),("y","0")],
            "initial occurrence cursors")
    unpaired,clear=s[9]["inner"]
    expect(unpaired,("!","paired"))
    _,loop=clear["inner"]
    start,_,test,step,drop=loop["inner"]
    expect(init(start,"j"),"0")
    expect(test,("<","j",("out.plain.size",)))
    expect(step,("++","j"))
    expect(drop["inner"][0],("operator==",("out.plain.at","j"),"marker"))
    expect(drop["inner"][1],("=",("operator[]","out.sourceStart","j"),("-","1")))
    gate,body=s[10]["inner"]
    expect(gate,"paired")
    a,b,stop,run,token,issue,x,y=body["inner"]
    expect(init(a,"a"),("construct","int",("base.plain.indexOf","marker","x","default")))
    expect(init(b,"b"),("construct","int",("out.plain.indexOf","marker","y","default")))
    expect(stop["inner"][0],("||",("<","a","0"),("<","b","0")))
    checked(stop["inner"][1]["inner"][-1]["kind"]=="BreakStmt","end of object stream")
    expect(run,("operator()","textRun","x","a","y","b"))
    expect(init(token,"token"),("base.at","a"))
    extent=((("construct","QStringView","this.markdown"),"sliced"),"token.first",("+",("-","token.last","token.first"),"1"))
    expect(issue["inner"][0],("&&",("&&",("&&",(">=","token.first","0"),("<=","token.first","token.last")),
           ("<","token.last",("this.markdown.size",))),("this.bodyOwners.sameObject","b",extent)))
    expect(issue["inner"][1],("=",("operator[]","out.sourceStart","b"),"token.anchor"))
    expect(x,("=","x",("+","a","1")))
    expect(y,("=","y",("+","b","1")))
    missing=s[12]["inner"][-1]["inner"][-1]
    expect(missing["inner"][0],("&&",("<","at","0"),("operator==",("out.plain.at","i"),"marker")))
    expect(missing["inner"][1],("=","boundary",("-","1")))
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender OwnerKernel OwnerPath CellSpellingProgram.
(* The four placement fields are observed as canonical source values.
   The Qt comparison never consults the viewport-specific image size. *)
Record Placement := placement { imageWidth:nat; imageHeight:nat; original:Text; angle:Text }.
Definition noPlacement := placement 0 0 [] [].
Definition placed a b := andb (andb (andb (Nat.eqb (imageWidth a) (imageWidth b))
   (Nat.eqb (imageHeight a) (imageHeight b))) (equal (original a) (original b)))
   (equal (angle a) (angle b)).
Record ObjectKey := key { formulaKind:bool; payload:Text; alt:Text; title:Text; display:bool; location:Placement }.
Definition boolSame (a b:bool) := if a then b else negb b.
Definition sameObject (x y:option ObjectKey) :=
 match x,y with
 | None,None=>true
 | Some a,Some b=>occupied true true (boolSame (formulaKind a) (formulaKind b))
    (andb (andb (andb (equal (payload a) (payload b)) (equal (alt a) (alt b))) (equal (title a) (title b))) (placed (location a) (location b)))
    (boolSame (display a) (display b))
 | _,_=>false end.
Record SourceSlot := sourceSlot { anchor:nat; sourceKey:option ObjectKey; bounded:bool }.
Fixpoint pairSlots (xs:list SourceSlot) (ys:list (option ObjectKey)) : list (option nat) :=
 match xs,ys with
 | x::rest,y::tail=>
   (if andb (bounded x) (sameObject (sourceKey x) y) then Some (anchor x) else None)::
    pairSlots rest tail
 | _,_=>[] end.
Definition project xs ys :=
 if Nat.eqb (length xs) (length ys) then pairSlots xs ys else map (fun _=>None) ys.
"""


def fragments(m):
    row=m["writeInlineSlice"]
    checked(early(row[0],((("block.text",),"mid"),("-","start",("block.position",)),("-","stop","start")))
            ==("verbatim","block"),"literal code")
    start,_,bound,step,body=row[5]["inner"]
    expect(init(start,"it"),("block.begin",))
    expect(bound,("!",("it.atEnd",)))
    expect(step,("operator++","it"))
    part,a,z,send=body["inner"]
    expect(init(part,"fragment"),("it.fragment",))
    pos=("fragment.position",)
    expect(init(a,"a"),("qMax","start",pos))
    expect(init(z,"z"),("qMin","stop",("+",pos,("fragment.length",))))
    expect(send["inner"][0],("<","a","z"))
    expect(send["inner"][1],("out.insertText",((("fragment.text",),"mid"),("-","a",pos),("-","z","a")),
           ("fragment.charFormat",)))
    expect(init(row[6],"row"),("slice.begin",))
    returned(row[7],((("rect","row","pure",False,"default"),"render"),"row","default"))
    route=m["liveGapSource"]
    empty=("if",("verbatim","first"),("rect",),
           ("isolateCellMarkup","this.markdown","left","right",("defaultValue","QString")))
    checked(early(route[0],empty)==("==","start","stop"),"separate two exposed code spans after deletion")
    sep,lo,hi,branch=route[4]["inner"][-1]["inner"]
    expect(init(lo,"from"),("qMax","start",("b.position",)))
    expect(init(hi,"past"),("qMin","stop",("-",("+",("b.position",),("b.length",)),"1")))
    leaf=branch["inner"][-1]["inner"][-1]
    expect(leaf["inner"][0],("<","from","past"))
    expect(leaf["inner"][1]["inner"][0],("operator+=","value",("writeInlineSlice","b","from","past","pure")))
    returned(route[-1],("isolateCellMarkup","this.markdown","left","right",("move","value")))
    read,output=m["bodyGapSpelling"][-2:]
    accept=read["inner"][-1]["inner"][0]["inner"][-1]["inner"][-1]
    checked(early(accept,"proposal")==("&&",("&&",("operator==","visible","isolated"),
            ("operator==","visible","live")),("this.sameOwner","first","last",("parsed.begin",),
            ("parsed.lastBlock",))),"candidate requires text and semantic replay")
    returned(output,("operator()","splice","left","right",("this.liveGapSource","first","last",
             "after",("+","after","added"),"left","right")))
    return """Definition liveUnits a z p (runs:list Fragment) :=
  if Nat.eqb a z then [] else emitRange a z p runs.
Record Candidate := candidate { wire:Text; visible:Text; blocks:list Block }.
Fixpoint chooseGap isolated live rows (candidates:list Candidate) (fallback:Text) :=
 match candidates with
 | []=>fallback
 | t::ts=>if andb (andb (equal (visible t) isolated) (equal (visible t) live))
                  (sameOwner rows (blocks t))
          then wire t else chooseGap isolated live rows ts fallback
 end.
"""


def extract_recovery_path():
    m=methods("editor/bodyowners.h","Logical::BodyOwners",{"bind":5,"sameObject":2,"bindObjects":2})
    m.update(methods("editor/editor.h","Editor",{"documentCursorMap":0,"bodyGapSpelling":3,"liveGapSource":6,
                              "buildMarkdownCursorMap":4,"isolateCellMarkup":4,"codeSeam":3}))
    m["writeInlineSlice"]=editor_declaration("../document/markdownwriter.cpp","Markdown::writeInlineSlice",
        "FunctionDecl","writeInlineSlice",definition=True)["inner"][-1]["inner"]
    return slots(m)+fragments(m)+seams(m)


def seams(m):
    # The only new records are at the original raw coordinates of
    # complete code spans. Entity or padding removal comes afterwards.
    row=m['buildMarkdownCursorMap'][-2]['inner'][-1]['inner']
    test,body=unique(n for n in row if any(x.get('name')=='codeSpans'
                       for x in walk(n)))['inner']
    expect(test,('operator==','ch','96'))
    _,past,start,loop,pair,done=body['inner']
    expect(init(past,'past'),('+','tickStart',('ticks.end',('-','i','tickStart'))))
    expect(init(start,'start'),'i')
    expect(loop['inner'][0],('&&',('<','i','n'),('operator==',('operator[]','md','i'),'96')))
    expect(loop['inner'][1],('++','i'))
    gate,yes,no=pair['inner']
    expect(gate,('>','past','i'))
    add,_,pad,quoted,_,_,jump=yes['inner']
    expect(add,('out.codeSpans.append',('fields','start','past')))
    slice_=((('construct','QStringView','md'),'sliced'),'i',('-','stop','i'))
    expect(pad['inner'][0],('padded',slice_))
    expect(init(quoted,'encoded'),('protectedBody',slice_))
    expect(jump,('=','i','past'))
    checked(done['kind']=='ContinueStmt' and
            not any(x.get('name')=='codeSpans' for x in walk(no)),'no rejected pair')
    gate,locate,both=m['codeSeam']
    checked(early(gate,False)==('||',('>=','left','right'),
              ('!',('joins',('source.first','left'),('source.sliced','right')))),'two raw edges')
    first,end,past,parse,each,absent=init(locate,'atEdge')['inner'][-1]['inner']
    expect(init(first,'first'),('+',('construct','int',((('source.first','at'),'lastIndexOf'),'10','default')),'1'))
    expect(init(end,'end'),('source.indexOf','10','at','default'))
    expect(init(past,'past'),('if',('<','end','0'),('construct','int',('source.size',)),('construct','int','end')))
    expect(init(parse,'map'),('buildMarkdownCursorMap',
         ((('source.sliced','first',('-','past','first')),'toString'),),'default','default','default'))
    expect(each['inner'][1]['inner'][0]['inner'][-1],'map.codeSpans')
    checked(early(each['inner'][-1],True)==('==',('if','opener','span.first','span.past'),
            ('-','at','first')),'row relative endpoint')
    returned(absent,False)
    returned(both,('&&',('operator()','atEdge','left',False),('operator()','atEdge','right',True)))
    empty,body=m['isolateCellMarkup'][0]['inner']
    expect(empty,('markup.isEmpty',))
    guard,keep=body['inner']
    expect(guard['inner'][0],('codeSeam','source','left','right'))
    returned(keep,'markup')
    marker=unique(n['value'] for n in walk(guard['inner'][1]) if n.get('kind')=='StringLiteral')
    import json
    wire='::'.join(str(v) for v in json.loads(marker.removeprefix('u')).encode('ascii'))
    return """
Require CodeSpanProgram.
Definition CodeEdges := list (nat*nat).
Fixpoint atEdge (opener:bool) (offset:nat) (spans:CodeEdges) :=
 match spans with []=>false | (a,z)::rest=>
   if Nat.eqb (if opener then a else z) offset then true else atEdge opener offset rest end.
Definition emptyWrite (verbatim:bool) a z l r posA posZ firstRow lastRow :=
 if verbatim then [] else
 if andb (andb (Nat.ltb a z) (CodeSpanProgram.joins l r))
         (andb (atEdge false posA firstRow) (atEdge true posZ lastRow))
 then %s::[] else [].
""" % wire
