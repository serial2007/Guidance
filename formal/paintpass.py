"""The document is drawn once. Lower the native draw and the projected
leaf walk. Qt supplies the actual line metrics and rasterization."""
if __package__:
    from .frames import methods, expect, init, early, returned, checked, expr, strip
    from .viewport import editor_declaration, lower, walk
else:
    from frames import methods, expect, init, early, returned, checked, expr, strip
    from viewport import editor_declaration, lower, walk


def check_bands(m):
    upper,lower_,result=m["cutBand"]
    expect(upper["inner"][0],"this.cutTop")
    expect(lower_["inner"][0],"this.cutBottom")
    expect(upper["inner"][1],("box.setTop",("qMax",("box.top",),"first")))
    expect(lower_["inner"][1],("box.setBottom",("qMin",("box.bottom",),"last")))
    returned(result,"box")
    old,pixels,cut,restore=m["paintBand"]
    guard=early(old,("this.cutBand","clip","first","last"))
    checked(guard==("||",("||",(">",("device.type",),"TxScale"),("!",("device.isInvertible",))),
                    ("<=",("device.m22",),"0")),"positive device-axis branch")
    expect(init(pixels,"pixels"),("construct","QRectF",((("device.mapRect","clip"),"toAlignedRect"),)))
    expect(cut["inner"][0],("||","this.cutTop","this.cutBottom"))
    snap,clamp,empty=cut["inner"][1]["inner"]
    edge=next(x for x in walk(snap) if x["kind"]=="ReturnStmt")
    returned(edge,("round",((("device.map",("rect","0","y")),"y"),)))
    expect(clamp,("operator=","pixels",("this.cutBand","pixels",("operator()","edge","first"),
                                      ("operator()","edge","last"))))
    checked(early(empty,("defaultValue","QRectF"))==("pixels.isEmpty",),"no inverse of an empty clip")
    returned(restore,((("device.inverted","default"),"mapRect"),"pixels"))


def lower_draw(m):
    offset,painter,canvas,dpr,antialias,move,_,caret,palette,clip,selection,layout,highlights,draw=m['drawRichText']
    expect(init(offset,'offset'),'frame.offset')
    expect(init(painter,'painter'),('view.viewport',))
    expect(canvas,('alignCanvas','painter','default'))
    expect(init(dpr,'dpr'),((('view.viewport',),'devicePixelRatioF'),))
    expect(antialias,('painter.setRenderHint','Antialiasing',
        ('!',('qFuzzyCompare','dpr',('construct','qreal',('qRound','dpr'))))))
    expect(move,('painter.translate',('operator-','offset')))
    expect(caret,('=','context.cursorPosition','cursor'))
    expect(palette,('operator=','context.palette',('view.palette',)))
    expect(clip,('operator=','context.clip',('dirty.translated','offset')))
    expect(selection['inner'][-1],('context.selections.append',('fields','extra.cursor','extra.format')))
    expect(init(layout,'layout'),((('view.document',),'documentLayout'),))
    expect(init(highlights['inner'][1],'__range1'),'frame.highlights')
    aligned,issue=highlights['inner'][-1]['inner']
    expect(init(aligned,'fill'),('strip.raster',('painter.deviceTransform',)))
    gate,fill=issue['inner']
    expect(gate,('context.clip.intersects','fill'))
    expect(fill,('painter.fillRect','fill','strip.brush'))
    expect(draw,('layout.draw',('&','painter'),'context'))
    guard,save,move,clip,draw,restore=m['ViewportLayout']
    checked(early(guard,None)==('!',('this.current',)),'only current layout')
    expect(save,('p.save',))
    expect(move,('p.translate','0','this.offset'))
    expect(init(clip,'clip'),('if',('context.clip.isValid',),
           ('context.clip.translated','0',('-','this.offset')),('rect',('rect',),('construct','QSizeF','this.viewport'))))
    expect(draw,('this.flow.draw','p','context.palette','clip','context.selections','context.cursorPosition','this.screen'))
    expect(restore,('p.restore',))
    gate,loop=m['ViewportFlow']
    checked(early(gate,None)==('!',('this.current',)),'only current flow')
    start,_,bound,step,draw=loop['inner']
    expect(init(start,'i'),'this.visible.span.first')
    expect(bound,('<','i','this.visible.span.end'))
    expect(step,('++','i'))
    fn,p,colors,pos,past,band,selections,cursor,images=strip(draw)['inner']
    expect(fn,(('operator->',('this.visible.piece','i')),'draw'))
    checked([expr(x) for x in [p,colors,band,selections,cursor,images]]==
            ['p','palette','clip','ranges','cursor','images'],'same leaf pass')
    checked([expr(x) for x in strip(pos)['inner']]==['0',('this.local','i')],'one leaf origin')
    expect(past,("this.local",("+","i","1")))
    _,delta,_,_,_,empty,band,skip,context,save,crop,translate,paint,restore=m['FlowLeaf']
    expect(init(delta,'offset'),('operator-','at',('rect','0','this.origin')))
    checked(early(empty,None)==('clip.isEmpty',) and early(skip,None)==('band.isEmpty',),'empty bands')
    expect(init(band,'band'),('this.paintBand',('p.deviceTransform',),'clip',('at.y',),'past'))
    check_bands(m)
    expect(context,('operator=','context.clip',('band.translated',('operator-','offset'))))
    expect(save,('p.save',))
    expect(crop,('p.setClipRect','band','IntersectClip'))
    expect(translate,('p.translate','offset'))
    call,doc,images,body,base=strip(paint)['inner']
    expect(call,'paintWith')
    expect(doc,('&','this.paint'))
    expect(images,'images')
    action,=strip(body)['inner'][-1]['inner']
    expect(action,((('this.paint.documentLayout',),'draw'),'p','context'))
    expect(base,('-','this.range.first','this.prefix'))
    expect(restore,('p.restore',))
    return """From Corelib Require Import Lists.ListDef.
Require Import EditRender.
(* Origins, clips, cursor and device bands are opaque identifiers.
   The trace records invocations, not successful rendering of pixels. *)
Record Pass := drawAt { origin:nat; clip:nat; caret:nat }.
Definition bodyPass offset dirty cursor := [drawAt offset dirty cursor].
Definition leaf (hasClip hasBand:bool) off band cursor :=
 if hasClip then (if hasBand then [drawAt off band cursor] else []) else [].
Fixpoint visits pos count :=
 match count with 0=>[] | S n=>pos::visits (S pos) n end.
Definition window (layout flow:bool) start stop :=
 if layout then (if flow then visits start (stop-start) else []) else [].
"""


def extract_paint():
    parts={'drawRichText':editor_declaration('editor.h','MonoMetrics::drawRichText','FunctionDecl',
                                              'drawRichText',definition=True)['inner'][-1]['inner']}
    for name,n in [('ViewportLayout',2),('ViewportFlow',6),('FlowLeaf',8)]:
        parts[name]=methods('editor/editor.h','Rendering::'+name,{'draw':n})['draw']
    parts.update(methods("editor/editor.h","Rendering::FlowLeaf",{"paintBand":4,"cutBand":3}))
    parts.update(methods("editor/editor.h","Rendering::Viewpoint",dict(collectBodyRows=1,rowGeometry=3,lineBottom=1)))
    rows=parts["collectBodyRows"]
    parts.update(methods("editor/viewportlayout.h","Rendering::ViewportLayout",dict(visualLines=1)))
    parts.update(methods("editor/writingpage.h","WritingPage",dict(drawCodeNumbers=2,displayedFormulaFrame=2,
                                                                 bodyRowRect=2,justifiedRow=1)))
    paint=editor_declaration("editor.h","MonoMetrics::drawCodeUnderlay","FunctionDecl",
                             "drawCodeUnderlay",definition=True)["inner"][-1]["inner"]
    return lower_draw(parts)+lower_underlay(rows,paint)+bands+lower_geometry(parts)


def lower_underlay(rows, paint):
    # Project visible rows after clipping. The rectangles remain opaque;
    # derive which ones enter the underlay from their enclosing conditions.
    _,_,_,prior,loop,last=rows
    expect(init(prior,'previousRow'),('-','2'))
    n,_,measured,kind,pitch,geometry,rect,_,append,decorations,branch,_=loop['inner'][-1]['inner']
    expect(init(n,'n'),('b.blockNumber',))
    expect(init(measured,'measuredBox'),((('doc.documentLayout',),'blockBoundingRect'),'b'))
    expect(init(pitch,'pitch'),('if','mono',('this.rowStep','b'),'0'))
    expect(init(geometry,'geometry'),('rowGeometry','b','measuredBox','pitch'))
    expect(init(rect,'rect'),'geometry.bounds')
    expect(append,('frame.rows.append',('fields','n','rect',('rect.topLeft',),'geometry.first')))
    expect(decorations,('this.collectDecorations','frame','b','rect'))
    expect(init(kind,'mono'),('verbatim','b'))
    guard,block=branch['inner']
    brush,painted=block['inner']
    background=lambda b:((('this.displayBlockFormat',b),'background'),)
    expect(init(brush,'brush'),background('b'))
    enabled,actions=painted['inner']
    acquire,band,prev,bridge,_,mark=actions['inner']
    expect(init(acquire,'ink'),'geometry.ink')
    expect(init(prev,'previous'),('b.previous',))
    expect(mark,('=','previousRow','n'))
    step,body=band['inner']
    joins,join=bridge['inner']
    valid,add=join['inner'][-1]['inner']
    atEnd,end=last['inner']
    b,brush,tail=end['inner']
    expect(init(b,'b'),('doc.findBlockByNumber','previousRow'))
    expect(init(brush,'brush'),background('b'))
    follows,extend=tail['inner']
    good,extra=extend['inner'][-1]['inner']
    sites=[body['inner'][-1],add,extra]
    for node,box in zip(sites,['ink','join','tail']):
        expect(node,('frame.codeShades.append',('fields',box,'brush')))
    checked([node for root in rows for node in walk(root)
             if node.get('kind')=='MemberExpr' and node.get('name')=='codeShades']==
            [next(x for x in walk(site) if x.get('name')=='codeShades') for site in sites],
            'all code background producers')
    _,draw=paint
    expect(init(draw['inner'][1],'__range1'),'frame.codeShades')
    skip,_,fill=draw['inner'][-1]['inner']
    expect(fill,('painter.fillRect','shade.bounds','shade.brush'))
    checked(skip['inner'][1]['kind']=='ContinueStmt','dirty clip')
    leaves={'mono':'verbatim',('!=',('brush.style',),'NoBrush'):'hasBrush',
            ('>','pitch','0'):'pitched',('sameVerbatim','previous','b'):'samePrev',
            ('operator==',background('previous'),'brush'):'prevBrush',('join.isValid',):'nonempty',
            ('>=','previousRow','0'):'recorded',('frame.rows.isEmpty',):'empty',
            ('==','previousRow',(('frame.rows.constLast',),'number')):'lastRecorded',
            ('sameVerbatim','b',('b.next',)):'sameNext',
            ('operator==',background(('b.next',)),'brush'):'nextBrush',('tail.isValid',):'extends',
            ('dirty.intersects',((('shade.bounds.translated',('operator-','frame.offset')),'toAlignedRect'),)):'damaged'}
    return """
(* One observation per visible row. The footer uses the last recorded
   row number. Each opaque box includes its brush. *)
Definition eligible (verbatim hasBrush:bool) := andb %s %s.
Definition bands (verbatim hasBrush pitched samePrev prevBrush nonempty:bool) (ink join:nat) :=
 if eligible verbatim hasBrush then
  (if %s then [ink] else []) ++ (if andb %s %s then [join] else [])
 else [].
Definition footer (recorded empty lastRecorded sameNext nextBrush extends:bool) (box:nat) :=
 if andb %s (andb %s %s) then [box] else [].
Definition fillBand (damaged:bool) (box:nat) := if %s then [] else [box].
""" % tuple(lower(expr(node),leaves) for node in
            [guard,enabled,step,joins,valid,atEnd,follows,good,skip['inner'][0]])


bands="""
(* Each value names a DEVICE pixel edge relative to a common origin.
   Monotonicity of Qt's active positive vertical scale, stable mapping
   and clipping remain external; no numerical stability of (y-h)+h
   is needed. Neighbours read the same offset by index. *)
Record Band:=band { top:nat; bottom:nat }.
Definition crop upper lower first last area :=
 band (if upper:bool then Nat.max (top area) first else top area)
      (if lower:bool then Nat.min (bottom area) last else bottom area).
Definition devicePass (edge:nat->nat) i area :=
 crop true true (edge i) (edge (S i)) area.
Definition owns y area:=andb (Nat.leb (top area) y) (Nat.ltb y (bottom area)).
Fixpoint contributing edge y area rows:=
 match rows with []=>[] | i::t=>
 let more:=contributing edge y area t in
 if owns y (devicePass edge i area) then i::more else more end.
"""


def lower_geometry(parts):
    invalid,lookup,selection=parts["visualLines"]
    checked(early(invalid,"nullptr")==("!",("b.isValid",)),"no expired layout")
    returned(selection,("if","window",("window.paintLines",("b.blockNumber",)),("b.layout",)))
    lines,count,rows,scale,head,leading,ink,choose,result=parts["rowGeometry"]
    expect(init(lines,"lines"),("visualLines","b"))
    expect(init(count,"count"),("if","lines",("lines.lineCount",),"0"))
    expect(init(rows,"rows"),("displayedLines","count",("==",("b.length",),"1"),(">",("rect.height",),"0")))
    expect(scale["inner"][0],("usePitch",(">","pitch","0"),"rows"))
    expect(scale["inner"][1],("rect.setHeight",("*",("construct","qreal","pitch"),"rows")))
    expect(init(head,"first"),("if","count",((((("lines.lineAt","0"),"rect"),),"translated"),
           ("rect.topLeft",)),"rect"))
    expect(leading["inner"][0],("&&",(">","pitch","0"),"rows"))
    move,height=leading["inner"][1]["inner"]
    expect(move,("first.moveTop",("rect.top",)))
    expect(height,("first.setHeight","pitch"))
    expect(init(ink,"glyphs"),("if","count",((("lines.boundingRect",),"translated"),("rect.topLeft",)),("rect",)))
    expect(init(choose,"ink"),("if",("useGlyphBox",(">",("glyphs.width",),"0"),
           (">",("glyphs.height",),"0")),"glyphs","rect"))
    returned(result,("fields","rect","first","ink"))
    body=parts["collectBodyRows"][4]["inner"][-1]["inner"]
    expect(init(body[10]["inner"][1]["inner"][1]["inner"][1]["inner"][0],"ink"),"geometry.ink")
    number=parts["drawCodeNumbers"][-1]["inner"][-1]["inner"]
    expect(number[1]["inner"][0],("!",("showGutter",("sourceLine","b"),"numbers",("code","b"))))
    expect(number[3]["inner"][0],("!",("run.valid",)))
    expect(init(number[4],"n"),("+",("-",("b.blockNumber",),"run.first"),"1"))
    expect(number[6]["inner"][0],("||",("||",("<=",("rect.height",),"0"),("<",("rect.bottom",),"0")),
                                   (">=",("rect.top",),((("this.viewport",),"height"),))))
    expect(init(parts["lineBottom"][-3],"line"),("this.lineBox","cursor","default"))
    returned(parts["lineBottom"][-1],("qCeil",("line.bounds.bottom",)))
    row,measured=parts["bodyRowRect"][1]["inner"][1]["inner"]
    expect(init(row,"line"),("this.surface.lineBox","c","default"))
    expect(measured["inner"][0],(">=","line.number","0"))
    expect(init(parts["justifiedRow"][3],"lines"),("visualLines","b"))
    expect(init(number[5],"rect"),("row.firstLine.translated",("operator-","frame.offset")))
    formula=parts["displayedFormulaFrame"]
    expect(init(formula[5],"lines"),("visualLines",("cursor.block",)))
    expect(init(formula[7],"line"),("lines.lineAt","object.number"))
    return """
Require Kernel.
(* Nonnegative lengths in a common subpixel unit. The actual shaping
   and representability of a product in qreal remain device contracts. *)
Record Lines:=layout { shaped:nat; leading:nat; inkWidth:nat; inkHeight:nat }.
Record RowGeometry:=geometry { extent:nat; firstHeight:nat; backgroundWidth:nat }.
Definition visual (window:bool) (leaf native:Lines):=if window then leaf else native.
Definition positive n:=Nat.ltb 0 n.
Definition rowGeometry window leaf native empty width measured pitch:=
 let actual:=visual window leaf native in
 let n:=shaped actual in
 let count:=Kernel.displayedLines n empty (positive measured) in
 let fixed:=Kernel.usePitch (positive pitch) count in
 let height:=if fixed then pitch*count else measured in
 let first:=if fixed then pitch else if positive n then leading actual else height in
 let glyphs:=andb (positive n) (Kernel.useGlyphBox (positive (inkWidth actual)) (positive (inkHeight actual))) in
 geometry height first (if glyphs then inkWidth actual else width).
(* The caller supplies the viewport comparisons in signed coordinates. *)
Definition gutter literal numbered fenced valid below above number start row:=
 if andb (Kernel.showGutter literal numbered fenced)
    (andb valid (andb (positive (firstHeight row)) (negb (orb below above))))
 then Some (S (number-start)) else None.
"""
