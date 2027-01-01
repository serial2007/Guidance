(* Source -> lexical tokens. No library callbacks, preassigned ranges,
   disambiguation decisions or diagnostic bits enter this pass. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations SourceLex NativeSyntax NativeEntities ScopeNative ScopeProgram
  MathKernel MathProgram InlineProgram ContainerProgram MarkupProgram ScopeBoundaries.
Require HtmlKernel ImageLabelProgram LocationLoop PayloadProgram CodeSpanProgram.
Open Scope md_scope.

Definition Attributes := list (Text*Text).
Fixpoint lookupName (key:Text) (xs:Attributes) :=
 match xs with
 | []=>None
 | (k,v)::rest=>if same k key then Some v else lookupName key rest
 end.
Definition getName key xs :=
 match lookupName key xs with None=>[] | Some v=>v end.
Definition scalar n :=
 if orb (Nat.eqb n 0) (orb (between 55296 57343 n) (Nat.ltb 1114111 n)) then []
 else if Nat.ltb n 65536 then [n]
 else let v:=n-65536 in (55296+Nat.div v 1024)::(56320+Nat.modulo v 1024)::[].
Fixpoint numeric radix val digits : Text :=
 match digits with
 | []=>scalar val
 | x::xs=>
   let c:=lowerChar x in
   let d:=if digit c then c-48 else if between 97 102 c then c-87 else radix in
   if Nat.ltb d radix then numeric radix (val*radix+d) xs else []
 end.
Definition entityName name :=
 match name with
 | []=>[]
 | 35::ds=>
   let hex:=headIs (fun c=>Nat.eqb (lowerChar c) 120) ds in
   let digits:=if hex then skipn 1 ds else ds in
   if Nat.leb (length digits) (if hex then 6 else 7)
   then numeric (if hex then 16 else 10) 0 digits else []
 | c::cs=>getName cs (namedGroup c)
 end.
Definition entity tail :=
 match findText [59] (firstn (referenceLimit-1) tail) with
 | Some n=>let value:=entityName (firstn n tail) in
    if isEmpty value then None else Some (n+2,value)
 | None=>None end.
Fixpoint decode fuel s : Text :=
 match fuel,s with
 | _,[]=>[]
 | 0,_=>s
 | S k,c::tail=>
   match (if Nat.eqb c 38 then entity tail else None) with
   | Some (n,value)=>value++decode k (skipn n s)
   | None=>c::decode k tail end
 end.
Definition entities s := decode (length s) s.
Definition isKey c := orb (orb (letter c) (digit c))
 (orb (Nat.eqb c 45) (orb (Nat.eqb c 95) (Nat.eqb c 58))).
Fixpoint quoteEnd q (s:Text) : option nat :=
 match s with
 | []=>None
 | 92::_::tail=>bump 2 (quoteEnd q tail)
 | c::tail=>if Nat.eqb q c then Some 0 else bump 1 (quoteEnd q tail)
 end.
Definition attrValue (s:Text) : Text*Text :=
 match s with
 | []=>([],[])
 | c::tail=>if quoted c then
     match quoteEnd c tail with
     | None=>(tail,[])
     | Some n=>(firstn n tail,skipn (S n) tail)
     end
   else (prefixWhile (fun x=>negb (white x)) s,dropWhile (fun x=>negb (white x)) s)
 end.
Fixpoint attributesOf fuel s : Attributes :=
 match fuel with
 | 0=>[]
 | S n=>
   let text:=leftTrim s in
   match text with
   | []=>[]
   | _::tail=>
     let name:=prefixWhile isKey text in
     if isEmpty name then attributesOf n tail else
     match leftTrim (dropWhile isKey text) with
     | 61::value=>let '(v,rest):=attrValue (leftTrim value) in
                   (lowerText name,entities v)::attributesOf n rest
     | other=>attributesOf n other
     end
   end
 end.

(* Preserve unknown declarations as well. A semicolon inside a quoted
   value or a CSS function cannot delimit a property. *)
Definition property (s:Text) : Text*Text :=
 let k:=prefixWhile (fun c=>negb (Nat.eqb c 58)) s in
 (lowerText (trim k),trim (skipn (S (length k)) s)).
Definition putProperty acc out :=
 let '(k,v):=property (reverseText acc) in
 if isEmpty k then out else (k,v)::out.
Fixpoint declarations st acc (s:Text) :=
 match s with
 | []=>putProperty acc []
 | c::tail=>
   if fieldBoundary st 59 c then putProperty acc (declarations (Plain [] 0) [] tail)
   else declarations (cssNext st c) (c::acc) tail
 end.
Definition cssRules := declarations (Plain [] 0) [].
Definition authorStyles attrs :=
 let css:=getName "style" attrs in
 map (fun kv=>(member (fst kv) styleKeys,kv)) (cssRules css).
Definition rawFace name :=
 match lookupName name inlineFaces with Some k=>k | None=>name end.

(* Kind, payload, tag identity, style and target form part of a cache key.
   In particular an image and text with the same label are never equal. *)
Inductive Style :=
 | MarkdownMark (marker width:nat)
 | HtmlFace (name face:Text) (attrs:Attributes) (css:list (bool*(Text*Text)))
 | Hyperlink (image:bool) (target title:Text).
Inductive Operation :=
 | TextRun (text:Text)
 | CodeRun (literal:Text)
 | Equation (display:bool) (tex:Text)
 | StartStyle (style:Style)
 | StopStyle (name:Text)
 | Toggle (c width:nat) (canStart canEnd:bool)
 | Picture (target alt:Text) (attrs:Attributes)
 | LinkText (label url title:Text)
 | SheetText (attrs:Attributes) (css:Text)
 | OpaqueHtml (tag text:Text)
 | SoftBreak | HardBreak | Bad.
Record Step := take { width:nat; op:Operation }.
Record Token := tokenAt { slice:Text; instruction:Operation }.
Definition tokenWidth s action := widthOf s (width action).
Definition text1 c := take 1 (TextRun [c]).
Definition errorAt n := take n Bad.

(* Names are restricted to the vocabulary pulled from markdownreader.cpp.
   '<2>' cannot open a tag. An unterminated attribute cannot borrow the
   angle bracket of the following tag. *)
Definition htmlName c := orb (letter c) (orb (digit c) (Nat.eqb c 45)).
Definition slashEnd s := headIs (Nat.eqb 47) (reverseText (trim s)).
Definition tagAllowed name :=
 orb (member name pairedTags) (orb (same name "br") (same name "img")).
Definition tagBoundary s :=
 match s with []=>true | c::_=>orb (white c) (orb (Nat.eqb c 62) (Nat.eqb c 47)) end.
Definition rawPrefix key s :=
 andb (starts key s)
 (if headIs letter (skipn 1 key) then tagBoundary (skipn (length key) s)
  else if same key "<!" then headIs letter (skipn 2 s) else true).
Fixpoint rawOwner s (pairs:Attributes) :=
 match pairs with
 | []=>None
 | (k,v)::tail=>if rawPrefix k s then Some (k,v) else rawOwner s tail
 end.
Fixpoint rawEnd (opening ending:Text) (s:Text) : option nat :=
 match s with
 | []=>None
 | _::rest=>if starts ending s then Some 0
             else if rawPrefix opening s then None else bump 1 (rawEnd opening ending rest)
 end.
Definition sheetFence (s:Text):=
 let t:=dropWhile horizontal (skipn 1 s) in
 andb (headIs (Nat.eqb LF) s)
  (HtmlKernel.lineBarrier (peek t) (peek (skipn 1 t)) (peek (skipn 2 t))).
Definition newSheet s:=orb (sheetFence s) (rawPrefix "<style" s).
Fixpoint sheetEnd st s : option (nat*nat) :=
 match s with
 | []=>None
 | c::rest=>
    let accepted:=match st with
    | Plain _ 0 | Slash _ | Failed=>true | _=>false end in
    let tail:=skipn 7 s in
    let extra:=length (prefixWhile white tail) in
    if andb accepted (andb (starts "</style" s) (headIs (Nat.eqb 62) (leftTrim tail)))
    then Some (0,8+extra)
    else if andb accepted (newSheet s) then None
    else match sheetEnd (cssNext st c) rest with
         | None=>None | Some (n,k)=>Some (S n,k) end
 end.
Definition readTag (tail:Text) : option Step :=
 let closing:=headIs (Nat.eqb 47) tail in
 let afterSlash:=if closing then skipn 1 tail else tail in
 let name:=lowerText (prefixWhile htmlName afterSlash) in
 let part:=dropWhile htmlName afterSlash in
 let start:=1+(if closing then 1 else 0)+length name in
 if andb (tagAllowed name) (tagBoundary part) then
  Some (match findUnquoted 62 0 part with
   | None=>errorAt start
   | Some n=>
     let tag:=firstn n part in let len:=start+S n in
     let attrs:=attributesOf n tag in
     if closing then take len (StopStyle name)
     else if negb (closedCss (getName "style" attrs)) then errorAt len
     else if same name "style" then
       let more:=skipn (S n) part in
       match sheetEnd (Plain [] 0) (lowerText more) with
       | None=>errorAt len
       | Some (k,w)=>let css:=firstn k more in
          if closedCss css then take (len+k+w) (SheetText attrs css)
          else errorAt (len+k+w)
       end
     else if same name "br" then take len HardBreak
     else if same name "img" then take len (Picture (getName "src" attrs) (getName "alt" attrs) attrs)
     else if slashEnd tag then take len (OpaqueHtml name tag)
     else take len (StartStyle (HtmlFace name (rawFace name) attrs (authorStyles attrs)))
   end)
 else None.
Definition asHtml tail :=
 let entire:=60::tail in
 let folded:=lowerText entire in
 match rawOwner folded rawTokens with
 | Some (k,v)=>
   let start:=length k in
   match rawEnd k v (skipn start folded) with
   | None=>errorAt start
   | Some n=>let total:=start+n+length v in
      take total (OpaqueHtml k (firstn total entire))
   end
 | None=>match readTag tail with
   | Some result=>result
   | None=>match findText ">" tail with
     | Some n=>let url:=firstn n tail in
       if andb (negb (any white url)) (orb (starts "https://" url)
             (orb (starts "http://" url) (starts "mailto:" url)))
       then take (2+n) (LinkText url url []) else text1 60
     | None=>text1 60 end
   end
 end.

(* Link definitions are assembled from their physical source lines before
   looking up uses, so a later definition can change an earlier owner. *)
Fixpoint foldLabel (previous:bool) s : Text :=
 match s with
 | []=>[]
 | c::rest=>if white c then
       if previous then foldLabel true rest else 32::foldLabel true rest
     else lowerChar c::foldLabel false rest
 end.
Definition normalizeLabel s := foldLabel false (trim s).
Definition referenceHead s : option (Text*Text) :=
 match leftTrim s with
 | 91::rest=>match balanced 91 93 0 rest with
   | Some n=>match skipn (S n) rest with
     | 58::t=>if blank (firstn n rest) then None else Some (normalizeLabel (firstn n rest),leftTrim t)
     | _=>None end
   | _=>None end
 | _=>None end.
Definition linkParts (target:Text) :=
 let url:=trim target in
 let tail:=match url with
 | 60::xs=>match findText ">" xs with Some k=>skipn (S k) xs | _=>url end
 | _=>dropWhile (fun x=>negb (white x)) url end in
 let title:=trim tail in
 match title with
 | []=>true
 | c::rest=>andb (orb (quoted c) (Nat.eqb c 40))
        (headIs (Nat.eqb (if Nat.eqb c 40 then 41 else c)) (reverseText rest))
 end.
Definition linkTail (refs:Attributes) label s : option (nat*Text) :=
 match s with
 | 40::rest=>match LocationLoop.close LocationLoop.Target 0 s with
   | None=>None | Some stop=>
     let inside:=firstn (stop-1) rest in
     if linkParts inside then Some (S stop,trim inside) else None end
 | 91::rest=>match balanced 91 93 0 rest with
   | None=>None
   | Some n=>let key:=normalizeLabel (if Nat.eqb n 0 then label else firstn n rest) in
     match lookupName key refs with Some t=>Some (n+2,t) | None=>None end end
 | _=>match lookupName (normalizeLabel label) refs with Some t=>Some (0,t) | None=>None end
 end.
(* Markdown forbids a link inside another link but admits an image
   label. Reject only an actual nested anchor, not a literal "](" inside
   an image, quoted sequence or code span. *)
Fixpoint nestedAnchor fuel refs s :=
 match fuel,s with
 | 0,_ | _,[]=>false
 | S n,c::rest=>
   let image:=andb (Nat.eqb c 33) (headIs (Nat.eqb 91) rest) in
   if orb (Nat.eqb c 91) image then
     let afterOpen:=if image then skipn 1 rest else rest in
     match balanced 91 93 0 afterOpen with
     | Some k=>let tail:=skipn (S k) afterOpen in
       match linkTail refs (firstn k afterOpen) tail with
       | Some (m,_)=>if image then nestedAnchor n refs (skipn m tail) else true
       | None=>nestedAnchor n refs rest end
     | None=>nestedAnchor n refs rest end
   else if Nat.eqb c 96 then match codeWidth s with
     | Some k=>nestedAnchor n refs (skipn k s)
     | None=>nestedAnchor n refs rest end
   else nestedAnchor n refs (skipn (escapedWidth s) s)
 end.
(* Keep the syntactic origin of the decoded character. A quoted
   semicolon or pipe is never a candidate dimension marker. *)
Definition imageUnit c tail :=
 if Nat.eqb c 38 then
  match entity tail with
  | Some (n,v)=>(map ImageLabelProgram.quoted v,skipn (n-1) tail)
  | None=>([ImageLabelProgram.plain c],tail) end
 else ([ImageLabelProgram.plain c],tail).
Fixpoint imageEvents fuel s : list ImageLabelProgram.Event :=
 match fuel,s with
 | S k,c::tail=>let '(events,more):=imageUnit c tail in events++imageEvents k more
 | _,_=>[] end.
Definition imageParts s := ImageLabelProgram.finish (imageEvents (length s) s).
Definition sizeAttributes (sizes:option (Text*Text)) : Attributes :=
 match sizes with
 | None=>[]
 | Some (w,h)=>(rawASCII "width",w)::[(rawASCII "height",h)] end.
(* Split before decoding. A space or quote supplied as data must
   never become a separator in the target grammar. *)
Definition splitTarget (target:Text) : Text*Text :=
 match target with
 | 60::more=>match findText ">" more with
   | Some k=>(firstn k more,trim (skipn (S k) more))
   | None=>(target,[]) end
 | _=>let after:=dropWhile (fun c=>negb (white c)) target in
      (firstn (length target-length after) target,trim after)
 end.
Definition readTitle (title:Text) :=
 match title with []=>[] | _::rest=>entities (firstn (length rest-1) rest) end.
Definition imageToken target label :=
 let '(alt,sizes):=imageParts label in
 let '(path,title):=splitTarget target in
 let attrs:=match title with
   | []=>sizeAttributes sizes
   | _=>(rawASCII "title",readTitle title)::sizeAttributes sizes end in
 Picture (entities path) alt attrs.
Definition anchorToken target label :=
 let '(path,title):=splitTarget target in
 LinkText label (entities path) (readTitle title).
Definition readLink refs image tail :=
 let begin:=if image:bool then 2 else 1 in
 match balanced 91 93 0 tail with
 | None=>errorAt begin
 | Some n=>
   let label:=firstn n tail in let more:=skipn (S n) tail in
   match linkTail refs label more with
   | Some (m,t)=>if andb (negb image) (nestedAnchor (length label) refs label)
                 then errorAt (begin+n+1+m)
                 else take (begin+n+1+m) (if image then imageToken t label else anchorToken t label)
   | None=>if orb image (headIs (Nat.eqb 40) more) then errorAt begin
           else text1 91
   end
 end.
(* Dispatch on the raw source first. No decoded entity is resubmitted
   to the lexical classifier or to the formula fence scanner. *)
Definition decodePayload s :=
 match stripStart PayloadProgram.prefix s with
 | None=>s
 | Some data=>if headIs (Nat.eqb 58) (reverseText data)
   then entities (firstn (length data-1) data) else s end.
Definition readEquation a rest :=
 let s:=a::rest in let d:=Nat.eqb a 36 in
 let m:=displayMath a (peek rest) in let n:=mathWidth d m in
 match mathWidthAt s with
 | None=>if mathFault d m (skipn n s) then errorAt n else take n (TextRun [peek rest])
 | Some w=>take w (Equation m (decodePayload (trim (firstn (w-n-n) (skipn n s)))))
 end.
Definition decodeInline s :=
 match stripStart CodeSpanProgram.codePrefix s with
 | None=>s
 | Some data=>if headIs (Nat.eqb 58) (reverseText data)
   then entities (firstn (length data-1) data) else s end.
Definition codeContent s :=
 let value:=map (fun x=>if Nat.eqb x LF then 32 else x) s in
 let raw:=if CodeSpanProgram.padded value then
    firstn (length value-2) (skipn 1 value) else value in
 decodeInline raw.
Definition lexicalStart c tail := leading c (peek tail) (openMath c (peek tail)).
Definition wordUnit c := orb (letter c) (orb (digit c) (Nat.leb 128 c)).
Definition nextToken (refs:Attributes) (prior:option nat) (s:Text) :=
 match s with
 | []=>errorAt 0
 | c::tail=>
   match lexicalStart c tail with
   | LineStart=>take 1 SoftBreak
   | HtmlStart=>asHtml tail
   | CodeStart=>
     let n:=equalRun 96 s in
     match codeWidth s with
     | Some w=>take w (CodeRun (codeContent (firstn (w-n-n) (skipn n s))))
     | None=>errorAt n end
   | ImageStart=>readLink refs true (skipn 1 tail)
   | LabelStart=>readLink refs false tail
   | MathStart=>readEquation c tail
   | EscapeStart=>
      if MarkupProgram.punctuation (peek tail) then take 2 (TextRun [peek tail])
      else if headIs (Nat.eqb LF) tail then take 2 HardBreak else text1 c
   | EmphasisStart=>
      let n:=equalRun c s in let more:=skipn n s in
      let l:=match prior with None=>false | Some x=>negb (white x) end in
      let r:=headIs (fun x=>negb (white x)) more in
      let inside:=match prior with None=>false | Some x=>andb (wordUnit x) (headIs wordUnit more) end in
      if andb (Nat.eqb c 95) inside then take n (TextRun (firstn n s))
      else if orb (orb l r) (Nat.leb 2 n) then take n (Toggle c n r l)
      else text1 c
   | PlainUnit=>match (if Nat.eqb c 38 then entity tail else None) with
     | Some (n,text)=>take n (TextRun text) | None=>text1 c end
   | DestinationStart | FieldEdge=>text1 c
   end
 end.

Fixpoint lex fuel refs prior s : list Token :=
 match s,fuel with
 | [],_=>[]
 | _,0=>[tokenAt s Bad]
 | _,S n=>let item:=nextToken refs prior s in
     let size:=tokenWidth s item in
     let raw:=firstn size s in
     tokenAt raw (op item)::lex n refs (Some (peek (reverseText raw))) (skipn size s)
 end.
Definition tokens refs s := lex (length s) refs None s.
Lemma lex_exact fuel refs : forall prior s, flat_map slice (lex fuel refs prior s)=s.
Proof.
 induction fuel;intros prior [|c tail];try reflexivity.
 - cbn [lex flat_map slice]. rewrite ScopeBoundaries.append_nil. reflexivity.
 - cbn [lex flat_map slice]. rewrite IHfuel. apply take_drop.
Qed.
