(* Resolve nested syntax before issuing any display command. Physical
   source, logical cells, text runs and paint rows use different ranks. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender SourceLex SourceMarkup NativeSyntax SourceBlocks InlineProgram
  ScopeNative ScopeProgram ContainerProgram.
Open Scope md_scope.

Record Run := inkOf { atRow:nat; marks:list Style; object:Operation }.
Record Pending := pending { styleAtOpen:Style; openedAt:nat }.
Record State := state {
 cursor:nat; held:list Pending; faults:list nat; edges:list (nat*nat); ink:list Run
}.
Definition initial := state 0 [] [] [] [].
Definition connect a b links :=
 if Nat.ltb a b then (a,b)::links else links.
Definition closeHTML title (p:Pending) :=
 match styleAtOpen p with HtmlFace name _ _ _=>same name title | _=>false end.
Definition closeMark symbol width_ (p:Pending) :=
 match styleAtOpen p with
 | MarkdownMark c n=>andb (Nat.eqb symbol c) (Nat.eqb width_ n)
 | _=>false end.
(* A link may own an object. Text-only faces cannot turn an image
   into bold text. Inline formula ink also admits its underline and CSS. *)
Definition objectStyle op style :=
 match op,style with
 | _,Hyperlink _ _ _ | _,HtmlFace _ _ _ _=>true
 | Picture _ _ _,_=>false
 | Equation false _,MarkdownMark 95 _=>true
 | Equation _ _,_=>false
 | _,_=>true end.
Fixpoint inherited op stack :=
 match stack with
 | []=>[]
 | p::ps=>if objectStyle op (styleAtOpen p)
          then styleAtOpen p::inherited op ps else inherited op ps
 end.
Definition pushText i active t out := inkOf i (inherited t active) t::out.

(* Link labels carry their own inline markup, but the destination is
   never read as syntax. A label cannot close any enclosing emphasis. *)
Fixpoint separators count : Text :=
 match count with 0=>[] | S n=>LF::separators n end.
Fixpoint expandLabel refs (ts:list Token) :=
 match ts with
 | []=>[]
 | t::tail=>
   match instruction t with
   | LinkText label url title=>
      tokenAt [] (StartStyle (Hyperlink false url title))::
      tokens refs label ++ tokenAt (separators (breaks (slice t)-breaks label))
          (StopStyle [])::expandLabel refs tail
   | _=>t::expandLabel refs tail
   end
 end.
Definition closeStyle title held_ :=
 match held_ with
 | []=>false
 | p::_=>match styleAtOpen p with
   | Hyperlink _ _ _=>isEmpty title
   | _=>closeHTML title p end
 end.

(* Adjacent runs share an edge. A closing run may discharge more
   than one active face. It must not cross a tag or a different marker. *)
Fixpoint pushMarks c n i stack :=
 match n with
 | 0=>stack
 | 1=>pending (MarkdownMark c 1) i::stack
 | S (S k)=>pushMarks c k i (pending (MarkdownMark c 2) i::stack)
 end.
Fixpoint consumeMarks c n i stack links :=
 match n with
 | 0=>Some (stack,links)
 | S _=>match stack with
     | []=>None
     | p::rest=>match styleAtOpen p with
       | MarkdownMark ch k=>
         if andb (Nat.eqb ch c) (Nat.leb k n) then
           consumeMarks c (n-k) i rest (connect (openedAt p) i links)
         else None
       | _=>None end end
 end.
(* The same run can close inner faces on its left and open new
   ones on its right. A different marker or an HTML tag is a barrier. *)
Fixpoint closingPart c n i stack links :=
 match stack with
 | p::ps=>match styleAtOpen p with
   | MarkdownMark ch k=>
     if andb (Nat.eqb ch c) (andb (Nat.ltb 0 k) (Nat.leb k n)) then
       closingPart c (n-k) i ps (connect (openedAt p) i links)
     else (n,stack,links)
   | _=>(n,stack,links) end
 | []=>(n,stack,links) end.
Definition canClose s k t :=
 match instruction t with
 | Toggle c n _ yes=>andb yes (andb (Nat.eqb c s)
           (orb (Nat.leb k n) (Nat.ltb 2 k)))
 | _=>false end.
Definition step underscoreCount (t:Token) (later:list Token) (st:State) :=
 let '(state i stack rejected joined out):=st in
 let end_:=i+breaks (slice t) in
 let span:=connect i end_ joined in
 let invalid:=state end_ stack (i::rejected) span out in
 let opening s:=state end_ (pending s i::stack) rejected span out in
 let closing:=match stack with
     | []=>invalid | x::rest=>state end_ rest rejected (connect (openedAt x) end_ span) out end in
 let put a:=state end_ stack rejected span (pushText i stack a out) in
 match instruction t with
 | StartStyle style=>opening style
 | StopStyle title=>if closeStyle title stack then closing else invalid
 | Toggle c n canStart canEnd=>
    match (if canEnd then consumeMarks c n end_ stack span else None) with
    | Some (rest,e)=>state end_ rest rejected e out
    | None=>
      let '(width_,outer,boundaries):=
        if canEnd then closingPart c n end_ stack span else (n,stack,span) in
      (* Identical adjacent faces have no observable boundary within
         a single delimiter run. Only a transition to a distinct face
         can divide such a run, otherwise retain the malformed source. *)
      let distinct:=negb (Nat.eqb (n-width_) width_) in
      if andb canStart (andb distinct (any (canClose c width_) later))
      then state end_ (pushMarks c width_ i outer) rejected boundaries out
      else if InlineProgram.unfinished c n underscoreCount canEnd canStart then invalid
           else put (TextRun (slice t))
    end
 | Bad=>invalid
 | SoftBreak=>state end_ stack rejected joined (pushText i stack SoftBreak out)
 | HardBreak=>state end_ stack rejected joined (pushText i stack HardBreak out)
 | a=>put a
 end.
Fixpoint scanTokens underscores st ts :=
 match ts with []=>st | t::rest=>scanTokens underscores (step underscores t rest st) rest end.
Definition inspect refs text :=
 scanTokens (countIf (Nat.eqb 95) text) initial (expandLabel refs (tokens refs text)).
Definition unresolved st i :=
 orb (any (Nat.eqb i) (faults st)) (any (fun p=>Nat.eqb (openedAt p) i) (held st)).
Definition throughRow st i :=
 fold_right (fun e last=>if Nat.eqb (fst e) i then reach last (snd e) else last) 0 (edges st).
Fixpoint runsAt i rs result :=
 match rs with
 | []=>result
 | r::tail=>runsAt i tail (if Nat.eqb (atRow r) i then r::result else result)
 end.

(* A cell is parsed independently. The row, column and paragraph
   coordinates here are emitted by the scanner, never requested by a UI. *)
Inductive Site :=
 | Outer (f:Form) (prefix_ path:Text)
 | Field (header:bool) (column paragraph:nat) (alignment:Alignment)
 | Separator (align:list Alignment).
Record Part := part {
 place:Site; originalText:Text; displayed:list Run; inCode:bool; inGrid:bool;
 invalidBlock:bool; invalidInline:bool; connectsTo:nat
}.
Definition partUnit a :=
 unitOf (originalText a) (inCode a) (inGrid a) (invalidBlock a) (invalidInline a) (connectsTo a).
Definition whereAt l :=
 Outer (form l) (prefix (physicalLine l)) (ancestors (physicalLine l)).
Definition cellFace lang :=
 let cut:=match findText cellStyleMarker lang with Some i=>i | None=>length lang end in
 let name:=entities (firstn cut lang) in
 let css:=entities (skipn (cut+length cellStyleMarker) lang) in
 let attrs:=(rawASCII "lang",name)::[(rawASCII "style",css)] in
 HtmlFace "code" "code" attrs (authorStyles attrs).
Definition ownedField refs head col align i s :=
 let site:=Field head col i align in
 match codeCell s with
 | Some (lang,text)=>part site s [inkOf 0 [cellFace lang]
                        (CodeRun (entities text))] true true false false 0
 | None=>let st:=inspect refs s in
      part site s (runsAt 0 (ink st) []) false true false (unresolved st 0) 0
 end.
Fixpoint cellParts refs head col align i xs :=
 match xs with
 | []=>[]
 | s::tail=>ownedField refs head col align i s::cellParts refs head col align (S i) tail
 end.
Fixpoint tableParts refs head col align cells :=
 match cells with
 | []=>[]
 | s::tail=>
   let '(a,rest):=match align with []=>(Default,[]) | x::xs=>(x,xs) end in
   cellParts refs head col a 0 (cellRows s) ++ tableParts refs head (S col) rest tail
 end.

Definition independent refs l :=
 let site:=whereAt l in let src:=wire (physicalLine l) in
 let plain content:=[part site src content false false false false 0] in
 match form l with
 | TableRow header align cells=>tableParts refs header 0 align cells
 | TableRule align=>[part (Separator align) src [] false true false false 0]
 | TableFault _=>[part site src [] false true true false 0]
 | Broken=>[part site src [] false false true false 0]
 | Fenced k=>[part site src
        (match k with Code=>[inkOf 0 [] (CodeRun (contents l))] | _=>[] end)
        true false false false 0]
 | DefinitionLine _ _ | Hidden | Gap | Rule=>plain []
 | _=>let st:=inspect refs (contents l) in
      [part site src (runsAt 0 (ink st) []) false false false (unresolved st 0) 0]
 end.

(* Consecutive prose may supply an inline peer. Fences, grids, headings,
   definitions and blank rows are complete structural cuts. *)
Fixpoint prosePrefix xs :=
 match xs with
 | []=>([],[])
 | l::tail=>if paragraph l then
      let '(a,b):=prosePrefix tail in (l::a,b)
    else ([],xs)
 end.
Fixpoint joinRows ls : Text :=
 match ls with
 | []=>[] | [l]=>contents l
 | l::tail=>reverseText (dropWhile (Nat.eqb 32) (reverseText (contents l)))++LF::joinRows tail
 end.
Definition htmlBoundary l :=
 let s:=leftTrim (contents l) in
 if headIs (Nat.eqb 60) s then
   let tail:=skipn 1 s in
   let name:=lowerText (prefixWhile htmlName (if headIs (Nat.eqb 47) tail then skipn 1 tail else tail)) in
   (* A stylesheet has no prose ink. Its LF cannot supply a space
      before the following table, even after a damaged predecessor. *)
   andb (tagAllowed name) (negb (member name
       (rawASCII "a"::rawASCII "span"::rawASCII "ruby"::rawASCII "style"::[])))
 else false.
Definition continuedEdge st i l tail :=
 match tail with
 | []=>false
 | r::_=>
    let p:=physicalLine l in let q:=physicalLine r in
    let nextPrefix:=trim (prefix q) in
    let startsItem:=andb (negb (isEmpty nextPrefix)) (negb (headIs (Nat.eqb 62) nextPrefix)) in
    let continues:=andb (negb (isEmpty (ancestors p)))
       (orb (negb (blank (prefix p))) (negb (isEmpty (ancestors q)))) in
    andb (negb (orb startsItem (unresolved st (S i))))
        (orb continues (orb (htmlBoundary l) (htmlBoundary r)))
 end.
Definition resolveBreak soft r :=
 match object r with
 | SoftBreak=>if orb soft (any (fun f=>match f with Hyperlink _ _ _=>true | _=>false end) (marks r))
              then r else inkOf (atRow r) (marks r) HardBreak
 | _=>r end.
Fixpoint projectGroup st base i ls :=
 match ls with
 | []=>[]
 | l::tail=>
   let end_:=throughRow st i in
   part (whereAt l) (wire (physicalLine l))
      (map (resolveBreak (continuedEdge st i l tail)) (runsAt i (ink st) [])) false false false
      (unresolved st i) (if Nat.ltb i end_ then base+end_ else 0)::
   projectGroup st base (S i) tail
 end.
Definition parseGroup refs base ls := projectGroup (inspect refs (joinRows ls)) base 0 ls.
Fixpoint prepare fuel refs base ls : list Part :=
 match ls,fuel with
 | [],_=>[]
 | _,0=>flat_map (independent refs) ls
 | l::tail,S n=>
   let '(parts_,remaining):=
     if paragraph l then
        let '(near,rest):=prosePrefix tail in (parseGroup refs base (l::near),rest)
     else (independent refs l,tail) in
   parts_++prepare n refs (base+length parts_) remaining
 end.
Definition documentParts (rows_:list Row) :=
 let shaped:=structure rows_ in prepare (length shaped) (dictionary shaped) 0 shaped.

(* A real E row displays its source, including failed delimiters. Do not
   keep any successfully parsed fragment from that same unit. *)
Definition visibleInk (p:Part) (damaged:bool) :=
 if damaged then [inkOf 0 [] (TextRun (originalText p))] else displayed p.
Definition unitRole (p:Part) (bad:bool) :=
 if bad then ErrorRow else
 match place p with
 | Outer (Fenced k) _ _=>k
 | Outer (DefinitionLine _ _) _ _ | Outer Hidden _ _ | Separator _=>Opening
 | _=>if inCode p then Code else Body
 end.
Fixpoint resolved (ps:list Part) (flags:list bool) :=
 match ps with
 | []=>[]
 | p::tail=>
   let '(d,rem):=match flags with []=>(true,[]) | b::bs=>(b,bs) end in
   (place p,visibleInk p d,row (originalText p) (unitRole p d))::resolved tail rem
 end.
