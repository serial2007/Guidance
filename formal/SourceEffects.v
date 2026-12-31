(* A run carries its enclosing faces in innermost-first order. Keep
   absent and explicitly reset attributes distinct. The same cascade
   operates inside labels, grid cells and ordinary paragraphs. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Balance SourceLex SourceMarkup SourceBlocks SourceLayers
  ContainerProgram ScopeNative InlineProgram EffectProgram.
Open Scope md_scope.

Fixpoint priorityRules (s acc:Attributes) : Attributes :=
 match s with []=>acc|h::t=>priorityRules t (h::acc) end.
Definition rev s := priorityRules s [].
Fixpoint filterRules (p:Text*Text->bool) (s:Attributes) : Attributes :=
 match s with []=>[]|h::t=>if p h then h::filterRules p t else filterRules p t end.
Definition one key value : Attributes := [(rawASCII key,rawASCII value)].
Definition inherent (face:Text) :=
 if same face "strong" then one "font-weight" "700" else
 if same face "em" then one "font-style" "italic" else
 if same face "del" then one "text-decoration" "line-through" else
 if same face "u" then one "text-decoration" "underline" else
 if same face "sup" then one "vertical-align" "super" else
 if same face "sub" then one "vertical-align" "sub" else [].
Definition properties (st:Style) : Attributes :=
 match st with
 | HtmlFace name face attrs _=>
   rev (cssRules (getName "style" attrs)) ++ inherent face ++
   (if same name "font" then
     map (fun kv=>if same (fst kv) "face" then (rawASCII "font-family",snd kv) else kv) attrs
    else [])
 | MarkdownMark 42 n=>
   (if Nat.leb 2 n then inherent "strong" else [])++
   (if Nat.odd n then inherent "em" else [])
 | MarkdownMark 95 _=>inherent "u"
 | MarkdownMark 126 _=>inherent "del"
 | _=>[]
 end.
Definition boldValue wt :=
 let v:=lowerText wt in
 orb (same v "bold") (andb (Nat.eqb (length v) 3) (headIs (between 54 57) v)).
Definition italicValue a := orb (same (lowerText a) "italic") (same (lowerText a) "oblique").
Definition contains word value :=
 match findText word (lowerText value) with Some _=>true|None=>false end.
(* A tag can add its own decoration without clearing a different one.
   A CSS declaration, including "none", specifies the complete set. *)
Fixpoint decoration wanted word faces :=
 match faces with
 | []=>false
 | f::more=>
   let outer:=decoration wanted word more in
   match f with
   | HtmlFace _ face attrs _=>
     match lookupName "text-decoration" (rev (cssRules (getName "style" attrs))) with
     | Some v=>contains word v
     | None=>orb (same wanted face) outer end
   | _=>orb (contains word (getName "text-decoration" (properties f))) outer
   end
 end.
Definition effect kind (faces:list Style) :=
 let props:=flat_map properties faces in
 let field key:=getName key props in
 if same kind "strong" then boldValue (field "font-weight") else
 if same kind "em" then italicValue (field "font-style") else
 if same kind "del" then decoration "del" "line-through" faces else
 if same kind "u" then decoration "u" "underline" faces else
 if same kind "sup" then same (field "vertical-align") "super" else
 if same kind "sub" then same (field "vertical-align") "sub" else
 any (fun f=>match f with HtmlFace _ name _ _=>same kind name|_=>false end) faces.

Definition textEffect kind (r:Run) :=
 let active:=effect kind (marks r) in
 let anchored:=any (fun m=>match m with Hyperlink _ _ _=>true|HtmlFace _ name _ _=>same name "a"|_=>false end) (marks r) in
 match object r with
 | Picture _ _ _=>false
 | Equation display _=>andb active (andb (same kind "u") (negb (orb anchored display)))
 | _=>andb active (negb (andb anchored (same kind "u")))
 end.
Definition bit (p:bool) n := if p then n else 0.
Definition effectBits r :=
 bit (textEffect "strong" r) 1 + bit (textEffect "em" r) 2 +
 bit (textEffect "del" r) 4 + bit (textEffect "u" r) 8 +
 bit (match object r with CodeRun _=>true|_=>textEffect "code" r end) 16 +
 bit (textEffect "sup" r) 32 + bit (textEffect "sub" r) 64.

(* A fence may have a trailing {style="..."} field. Only the final
   attribute is structural, and the literal body cannot supply it. *)
Definition fenceKey := 123::rawASCII "style="++[34].
Fixpoint fenceField (s:Text) : Text :=
 match s with
 | []=>[]
 | c::tail=>
    match stripStart fenceKey tail with
    | Some rest=>let css:=prefixWhile (fun k=>negb (Nat.eqb k 34)) rest in
        if andb (horizontal c) (same (trim (skipn (length css) rest)) (34::125::[]))
        then css else fenceField tail
    | None=>fenceField tail end
 end.
Definition authoredFence css :=
 filterRules (fun kv=>member (fst kv) (map rawASCII
     ("font-size"::"font-weight"::"font-style"::"text-decoration"::"vertical-align"::[])))
     (cssRules css).
Definition blocked (kv:Text*Text) :=
 member (fst kv) (map rawASCII ("font-family"::"--guidance-font-queue"::"--guidance-english"::[])).
Definition ownEffects (fenced:bool) info r :=
 if fenced then rev (authoredFence (fenceField info))
 else let css:=flat_map properties (marks r) in
 match object r,marks r with
 | CodeRun _,[HtmlFace _ _ attrs _]=>match lookupName "lang" attrs with
   | Some _=>rev (authoredFence (getName "style" attrs))
   | None=>filterRules (fun kv=>negb (blocked kv)) css end
 | CodeRun _,_=>filterRules (fun kv=>negb (blocked kv)) css | _,_=>css end.

(* No hypothesis about the preceding token stream. An actual closing
   delimiter pops exactly its own marker. Subsequent runs are calculated
   from the remaining stack even when the previous output was bold. *)
Theorem after_strong i pendingAt outer errors links out start later k spelling :
 let endToken:=tokenAt (42::42::[]) (Toggle 42 2 start true) in
 let before:=state i (pending (MarkdownMark 42 2) pendingAt::outer) errors links out in
 let after:=step k endToken later before in
 let next:=step k (tokenAt spelling (CodeRun spelling)) later after in
 held after=outer /\
 ink next=pushText (i+0) outer (CodeRun spelling) out.
Proof. destruct outer;split;reflexivity. Qed.
Theorem reset_is_final tag face attrs rest :
 effect "strong" (HtmlFace tag face ((rawASCII "style",rawASCII "font-weight:normal")::attrs) []::rest)=false.
Proof. reflexivity. Qed.

Theorem code_permission bad block family color :
 acceptsCode bad block family color=true <->
 bad=false /\ family=false /\ (block=false \/ color=false).
Proof. destruct bad,block,family,color;cbn;intuition discriminate. Qed.
Print Assumptions after_strong.
Print Assumptions code_permission.


(* Resolve each cell in the same cascade as its text. The associated
   sheet ends at a non-table block. Only syntactic CSS blocks are split. *)
Fixpoint sheetRules fuel (css:Text) : list (Text*Attributes) :=
 match fuel, findText [123] css with
 | S n, Some i=>
   let body:=skipn (S i) css in
   match findText [125] body with
   | Some j=>(trim (firstn i css),rev (cssRules (firstn j body)))::
             sheetRules n (skipn (S j) body)
   | None=>[] end
 | _,_=>[] end.
Definition fenceFace lang :=
 HtmlFace "code" "code" [(rawASCII "style",fenceField lang)] [].
Definition chooseFace heading fenced lang r :=
 let inherited_:=
   if heading:bool then marks r++[MarkdownMark 42 2] else marks r in
 inkOf (atRow r) (if fenced:bool then fenceFace lang::marks r else inherited_) (object r).
Definition resolveFace heading fenced lang r :=
 (effectBits (chooseFace heading fenced lang r),ownEffects fenced lang r).

(* Toggling a style is decided once per touched logical unit. *)
Definition paintUnit (repair fence family color:bool) a b l h inside
                     (old next:Attributes) :=
 if andb (acceptsCode repair fence family color) (touchesCode a b l h inside)
 then next else old.
Lemma reversed l h : Nat.ltb l h=false -> h<=l.
Proof.
 revert h. induction l;intros [|h] T;try discriminate;try apply le_0_n.
 change (Nat.ltb l h=false) in T. exact (le_n_S _ _ (IHl h T)).
Qed.
Theorem whole_code repair fence family color a b l h inside old next :
 let value:=paintUnit repair fence family color a b l h inside old next in
 (value=old \/ value=next) /\
 (value<>old -> repair=false /\ family=false /\ (fence=false \/ color=false) /\
  ((l<h /\ a<h /\ l<b) \/ (h<=l /\ inside=true /\ a<=l /\ l<=b))).
Proof.
 unfold paintUnit. destruct (acceptsCode repair fence family color) eqn:E;cbn [andb].
 2: intuition. apply code_permission in E.
 unfold touchesCode. destruct (Nat.ltb l h) eqn:H.
 - destruct (Nat.ltb a h) eqn:A, (Nat.ltb l b) eqn:B;cbn [andb];try intuition congruence.
   unfold Nat.ltb in *. apply (proj2 (le_bool _ _)) in H.
   apply (proj2 (le_bool _ _)) in A. apply (proj2 (le_bool _ _)) in B.
   unfold lt. intuition.
 - destruct inside,(Nat.leb a l) eqn:A,(Nat.leb l b) eqn:B;cbn [andb];try intuition congruence.
   apply (proj2 (le_bool _ _)) in A. apply (proj2 (le_bool _ _)) in B.
   apply reversed in H.
   intuition.
Qed.
Print Assumptions whole_code.
