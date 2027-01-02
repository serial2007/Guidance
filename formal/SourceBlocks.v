(* Recover containers and field boundaries from source offsets. Table
   admission requires its actual header, rule and continuing parent path.
   Neither the number of columns nor the number of cells is an input. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Rendering SourceLex SourceMarkup NativeSyntax ContainerProgram
  ContainerScope MathProgram MathKernel ScopeProgram InlineProgram.
Require GridScanProgram.
Open Scope md_scope.

(* The outside of a table row follows QString::trimmed. Inside a
   field, SourceFormat::cellValue strips horizontal ASCII padding only.
   In particular NBSP and ideographic space are authored data. *)
Definition fieldText (line:Text) (f:MathProgram.Span) :=
 GridScanProgram.trimmedField (firstn (stop f-first f) (skipn (first f) line)).
Definition protectedWidth (s:Text) :=
 let c:=peek s in let tail:=skipn 1 s in
 match lexicalStart c tail with
 | CodeStart=>match codeWidth s with Some n=>n | None=>equalRun 96 s end
 | MathStart=>match mathWidthAt s with Some n=>n | None=>mathWidth (Nat.eqb c 36) (displayMath c (peek tail)) end
 | EscapeStart=>escapedWidth s
 | _=>1
 end.
(* Mask only field separators already owned by another token. *)
Fixpoint hideBars fuel s : Text :=
 match fuel,s with
 | _,[]=>[]
 | 0,_=>s
 | S n,c::rest=>
   let k:=protectedWidth s in
   if Nat.leb 2 k then
    map (fun x=>if Nat.eqb x 124 then 120 else x) (firstn k s)++hideBars n (skipn k s)
   else c::hideBars n rest
 end.
Definition splitFields text :=
 let start:=if headIs (Nat.eqb 124) text then 1 else 0 in
 rawFields 0 start start (skipn start text).
Fixpoint edgeAt fields :=
 match fields with
 | []=>0
 | f::tail=>match tail with []=>S (stop f) | _=>edgeAt tail end end.
Definition openTail (s:Text) fields :=
 andb (negb (headIs (Nat.eqb 124) s))
   (andb (headIs (Nat.eqb 124) (reverseText s)) (Nat.eqb (edgeAt fields) (length s))).
Definition trailingEmpty s:=openTail s (splitFields s).
Fixpoint covering (endAt:nat) (fields:list MathProgram.Span) :=
 match fields with
 | []=>0
 | f::rest=>if Nat.leb endAt (stop f) then 0 else S (covering endAt rest)
 end.
Definition excessGuard text extra f rest :=
 let t:=skipn (first f) text in let s:=leftTrim t in
 match mathWidthAt s with
 | None=>0
 | Some n=>
   let endAt:=first f + (length t-length s)+n in
   let k:=covering endAt (f::rest) in
   match skipn k (f::rest) with
   | []=>0
   | z::_=>if andb (Nat.leb k extra) (blank (firstn (stop z-endAt) (skipn endAt text)))
           then k else 0
   end
 end.
Fixpoint wholeFields text extra fuel (fields:list MathProgram.Span) :=
 match fields,fuel with
 | f::rest,S n=>
   let k:=excessGuard text extra f rest in
   match skipn k fields with
   | z::tail=>span (first f) (stop z) false::wholeFields text extra n tail
   | []=>fields end
 | _,_=>fields
 end.
Definition columnsOf expected payload :=
 let s:=trim payload in
 if pipeIn s then
   let raw:=splitFields s in
   let rich:=splitFields (hideBars (length s) s) in
   let whole:=wholeFields s (length raw-expected) (length raw) raw in
   let chosen:=GridScanProgram.closeRow 0
     (if headIs (Nat.eqb 124) s then 1 else 0)
     (gridChoice expected raw whole rich (trailingEmpty s)) in
   let values:=map (fieldText s) chosen in
   if openTail s chosen then
     if Nat.eqb (S (length chosen)) expected then values++[[]] else values
   else values
 else [].
Inductive Alignment := Default | Left | Middle | Right.
Definition columnRule s :=
 let l:=headIs (Nat.eqb 58) s in
 let core:=if l then skipn 1 s else s in
 let width:=equalRun 45 core in let rest:=skipn width core in
 let r:=same rest [58] in
 if andb (Nat.ltb 0 width) (orb r (isEmpty rest))
 then Some (if l then if r then Middle else Left else if r then Right else Default)
 else None.
Fixpoint ruleColumns fields : option (list Alignment) :=
 match fields with
 | []=>Some []
 | f::fs=>match columnRule f,ruleColumns fs with
         | Some a,Some rest=>Some (a::rest) | _,_=>None end
 end.
Fixpoint splitCell fuel s accum : list Text :=
 match fuel,s with
 | _,[]=>[accum]
 | 0,_=>[accum++s]
 | S n,_=>
   match stripStart paragraphMarker s with
   | Some tail=>accum::splitCell n tail []
   | None=>let k:=match s with 96::_=>protectedWidth s | _=>escapedWidth s end in
     splitCell n (skipn k s) (accum++firstn k s)
   end
 end.
Definition cellRows s :=
 if cellOpaque s then [s] else splitCell (length s) s [].

(* The prefix is retained, including the distinction between a new item
   and a continuation with the same indentation width. Zero denotes a quote. *)
Record Physical := physicalRow {
  wire:Text; roleAt:Role; ancestors:list nat; prefix:Text; payload:Text;
  permitsGrid:bool; continuesGrid:bool
}.
Fixpoint physicalRows ctx (rs:list Row) :=
 match rs with
 | []=>[]
 | r::tail=>
   let s:=original r in let info:=ContainerProgram.scan ctx s in
   let state:=match role r with ErrorRow=>beginScope | _=>next info end in
   let pre:=firstn (prefixLength s info) s in
   let inside:=pendingText (body info) in
   physicalRow s (role r) (parents state) pre inside (allowGrid (body info))
     (tableContinuation ctx s)::physicalRows state tail
 end.
Definition ordinary p := match roleAt p with Body=>true | _=>false end.
Definition headerShape p q :=
 if andb (andb (ordinary p) (permitsGrid p)) (andb (ordinary q) (continuesGrid q))
 then match ruleColumns (columnsOf 0 (payload q)) with
 | Some (a::rest)=>
   let alignment:=a::rest in
   let header:=columnsOf (length alignment) (payload p) in
   if Nat.eqb (length header) (length alignment) then Some (alignment,header) else None
 | _=>None end
 else None.
Inductive Form :=
 | Paragraph | Heading (level:nat) | Rule | Gap
 | Task (checked:bool)
 | Fenced (role_:Role) | Broken
 | TableRow (header:bool) (align:list Alignment) (cells:list Text)
 | TableRule (align:list Alignment) | TableFault (align:list Alignment)
 | DefinitionLine (label destination:Text)
 | Hidden.
Record Line := entry { physicalLine:Physical; form:Form; contents:Text }.
Definition thematic s :=
 match trim s with
 | []=>false
 | x::tail=>
   let marks:=countIf (Nat.eqb x) tail in
   andb (orb (Nat.eqb x 45) (orb (Nat.eqb x 42) (Nat.eqb x 95)))
    (andb (Nat.leb 2 marks) (negb (any (fun c=>negb (orb (Nat.eqb x c) (horizontal c))) tail)))
 end.
Definition taskBox s :=
 match s with
 | 91::c::93::tail=>
    if andb (orb (isEmpty tail) (headIs horizontal tail))
            (orb (Nat.eqb c 32) (Nat.eqb (lowerChar c) 120))
    then Some (negb (Nat.eqb c 32),dropWhile horizontal tail) else None
 | _=>None end.
Definition ordinaryLine p :=
 let s:=payload p in let t:=leftTrim s in
 let h:=equalRun 35 t in let title:=skipn h t in
 if blank (wire p) then entry p Gap [] else
 if thematic (wire p) then entry p Rule [] else
 if andb (between 1 6 h) (orb (isEmpty title) (headIs horizontal title))
   then entry p (Heading h) (leftTrim title) else
 match taskBox s with
 | Some (flag,label)=>if any (Nat.ltb 0) (ancestors p)
                       then entry p (Task flag) label else entry p Paragraph s
 | None=>if andb (headIs (Nat.eqb 124) t) (Nat.leb 2 (length (columnsOf 0 s)))
         then entry p Broken (wire p) else entry p Paragraph s
 end.
Definition single p :=
 match roleAt p with
 | ErrorRow=>entry p Broken (wire p)
 | Body=>ordinaryLine p
 | k=>entry p (Fenced k) (payload p)
 end.
Definition dataFields (align:list Alignment) p :=
 if andb (ordinary p) (continuesGrid p) then
 let n:=length align in let fs:=columnsOf n (payload p) in
 if Nat.eqb n (length fs)
 then Some (TableRow false align fs)
 else if ScopeProgram.repairRow (length fs) (headIs (Nat.eqb 124) (trim (payload p)))
      then Some (TableFault align) else None
 else None.
Definition setext s :=
 match trim s with
 | []=>0
 | c::tail=>if any (fun v=>negb (Nat.eqb c v)) tail then 0 else
            if Nat.eqb c 61 then 1 else if Nat.eqb c 45 then 2 else 0
 end.
Fixpoint blocks (active:list Alignment) (xs:list Physical) :=
 match xs with
 | []=>[]
 | p::rest=>
   match (if isEmpty active then None else dataFields active p) with
   | Some owner=>entry p owner []::blocks active rest
   | None=>match rest with
     | []=>[single p]
     | q::tail=>match headerShape p q with
       | Some (alignment,fields)=>entry p (TableRow true alignment fields) []::
            entry q (TableRule alignment) []::blocks alignment tail
       | None=>
         let h:=setext (payload q) in
         if andb (andb (ordinary p) (ordinary q)) (andb (negb (blank (wire p))) (Nat.ltb 0 h))
         then entry p (Heading h) (payload p)::entry q Hidden []::blocks [] tail
         else single p::blocks [] rest
       end
     end
   end
 end.
Definition paragraph p := match form p with Paragraph | Task _=>true | _=>false end.
(* Reference labels may span physical LFs. The resolver consumes only
   the exact lines up to the colon and leaves the rest for the block pass. *)
Fixpoint labelExtent acc ls :=
 match ls with
 | []=>None
 | l::tail=>
    if paragraph l then
    let value:=acc++LF::contents l in
    match referenceHead value with
    | Some def=>Some (def,[entry (physicalLine l) Hidden []],tail)
    | None=>if any (Nat.eqb 93) (contents l) then None else
      match labelExtent value tail with
      | None=>None
      | Some (def,heads,rest)=>Some (def,entry (physicalLine l) Hidden []::heads,rest)
      end end
   else None
 end.
Definition candidate l rest :=
 let s:=leftTrim (contents l) in
 if andb (paragraph l) (headIs (Nat.eqb 91) s) then
 match referenceHead s with
 | Some def=>Some (def,[],rest)
 | None=>if any (Nat.eqb 93) s then None else labelExtent s rest end
 else None.
Definition titleLine t :=
 match trim t with
 | []=>false
 | c::rest=>andb (orb (ScopeProgram.quoted c) (Nat.eqb c 40))
      (headIs (Nat.eqb (if Nat.eqb c 40 then 41 else c)) (reverseText rest))
 end.
(* Consume definitions before resolving uses. The first definition wins,
   including a target declared after its use. *)
Fixpoint definitions fuel (xs:list Line) : list Line :=
 match fuel,xs with
 | 0,_=>xs | _,[]=>[]
 | S n,l::rest=>
   match candidate l rest with
   | None=>l::definitions n rest
   | Some ((label,sameRow),heads,unclaimed)=>
     let '(target,continuations,more):=
       match sameRow,unclaimed with
       | [],t::tail=>if andb (paragraph t) (negb (blank (contents t)))
                      then (trim (contents t),[entry (physicalLine t) Hidden []],tail)
                      else ([],[],rest)
       | _,_=>(sameRow,[],unclaimed) end in
     if blank target then entry (physicalLine l) Broken (wire (physicalLine l))::(heads++definitions n unclaimed)
     else
       let '(destination,hidden,tail):=match more with
         | t::ts=>if andb (paragraph t) (titleLine (contents t))
                  then (target++LF::contents t,[entry (physicalLine t) Hidden []],ts)
                  else (target,[],more)
         | []=>(target,[],[]) end in
       entry (physicalLine l) (DefinitionLine label destination) []::
        (heads++continuations++hidden++definitions n tail)
   end
 end.
Fixpoint dictionary xs : Attributes :=
 match xs with
 | []=>[]
 | l::tail=>match form l with
   | DefinitionLine label dest=>(label,dest)::dictionary tail
   | _=>dictionary tail end
 end.
(* A complete opaque span wins over apparent list/heading syntax in
   its payload. This pass sees the raw lines bounded by actual cells,
   blanks and fence owners. Unmatched starts have no such privilege. *)
Definition openToSpan l :=
 match form l with
 | TableRow _ _ _ | TableRule _ | TableFault _ | Fenced _ | Gap=>false
 | _=>ordinary (physicalLine l)
 end.
Definition rawScope s :=
 let t:=lowerText (leftTrim s) in
 orb (rawPrefix "<style" t)
 (match rawOwner t rawTokens with Some _=>true | _=>false end).
Fixpoint contiguous allowBlank ls : list Text :=
 match ls with
 | []=>[]
 | h::t=>if orb (openToSpan h) (andb allowBlank (blank (wire (physicalLine h))))
         then wire (physicalLine h)::contiguous allowBlank t else []
 end.
Definition physicalText xs :=
 match xs with []=>[] | x::rest=>x++flat_map (fun r=>LF::r) rest end.
Definition encapsulated t :=
 match instruction t with
 | Equation _ _ | CodeRun _ | SheetText _ _ | OpaqueHtml _ _
 | LinkText _ _ _ | Picture _ _ _ | StartStyle _=>true
 | _=>false end.
Fixpoint coveredUntil i ts :=
 match ts with
 | []=>0
 | t::rest=>let z:=i+breaks (slice t) in
     if andb (encapsulated t) (Nat.ltb i z)
     then Nat.max z (coveredUntil z rest)
     else if Nat.ltb i z then i else coveredUntil i rest
 end.
Definition hasOpening s :=
 any (fun x=>orb (orb (Nat.eqb x 36) (Nat.eqb x 92))
    (orb (orb (Nat.eqb x 60) (Nat.eqb x 96)) (Nat.eqb x 91))) s.
Definition continuation l :=
 let p:=physicalLine l in
 entry (physicalRow (wire p) Body [] [] (wire p) false false) Paragraph (wire p).
Definition interrupted wasProse l tail :=
 let p:=physicalLine l in let pre:=trim (prefix p) in
 let emptyItem:=andb (blank (payload p))
      (match tail with []=>wasProse | h::_=>orb wasProse (openToSpan h) end) in
 let number:=prefixWhile digit pre in
 andb (any (Nat.ltb 0) (ancestors p))
  (orb emptyItem (andb wasProse (andb (negb (isEmpty number)) (negb (same number "1"))))).
Fixpoint protectSpans wasProse covered ls :=
 match ls with
 | []=>[]
 | l::tail=>
   match covered with
   | S n=>continuation l::protectSpans true n tail
   | 0=>
     let live:=openToSpan l in
     let n:=if andb live (hasOpening (wire (physicalLine l)))
      then coveredUntil 0 (tokens [] (physicalText (contiguous (rawScope (wire (physicalLine l))) ls))) else 0 in
     let next:=if andb live (interrupted wasProse l tail) then continuation l
               else if Nat.ltb 0 n then entry (physicalLine l) Paragraph (contents l)
               else l in
     next::protectSpans (andb (paragraph next) (isEmpty (ancestors (physicalLine next)))) n tail
   end
 end.
(* Adjacent delimiters own a single empty editable payload. It is a
   projection only. The source string has no additional LF. *)
Fixpoint codeGaps ls :=
 match ls with
 | []=>[]
 | l::rest=>
    let implicit:=match form l,rest with
      | Fenced Opening,z::_=>match form z with
        | Fenced Closing=>[entry (physicalRow [] Code [] [] [] false false) (Fenced Code) []]
        | _=>[] end
      | _,_=>[] end in
    l::implicit++codeGaps rest
 end.
Definition structure rs :=
 let b:=blocks [] (physicalRows beginScope rs) in codeGaps (definitions (length b) (protectSpans false 0 b)).
