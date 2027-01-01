(* Recover the program's changes from the source, beginning with the
   parser events rather than a cooperative list of endpoints. One
   invocation handles a single eligible text interval inside one block. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor Rank Balance Bridge
 NativeEdit Selection Restriction ScopeBoundaries InlineScope SourceLex
 SourceMarkup MathKernel MathProgram MathScope FormulaWriterProgram
 FormulaReceiptsProgram WebFormulaProgram ClipboardMath.
Require DelimiterCompetition CallbackProgram FormulaReceipts.
Set Implicit Arguments.
Definition observe xs:=issue (originalUnits xs) (shielded xs).
Definition segment xs r:=
 let d:=Nat.eqb (peek (shielded xs)) 36 in
 let m:=displayed r in
 let w:=mathWidth d m in
 Delimited d m (firstn (width r-(w+w)) (skipn w (originalUnits xs))).
Lemma strip_inside d m raw tail :
 let w:=mathWidth d m in
 firstn (length (candidate d m raw)-(w+w)) (skipn w (candidate d m raw++tail))=raw.
Proof.
 intro w. assert (A:length (beginToken d m)=w) by now destruct d,m.
 assert (B:length (endToken d m)=w) by now destruct d,m.
 unfold candidate. rewrite !length_app,A,B,assoc, (comm w (length raw)),<-assoc,cancel_end.
 rewrite <-app_assoc,<-A,drop_prefix,<-app_assoc,keep_prefix. reflexivity.
Qed.
Lemma restored xs r : observe xs=Some r ->
 let part:=segment xs r in
 incoming part=map Glyph (firstn (width r) (originalUnits xs)) /\
 valueOf part=Some (value (payload r) (displayed r)) /\
 length (incoming part)=width r /\ width r<=length xs.
Proof.
 intros E part. destruct (FormulaReceipts.receipt_owner xs E) as
 [d [m [p [raw [t [tail [S [O [_ [_ [_ R]]]]]]]]]]].
 assert (D:Nat.eqb (peek (shielded xs)) 36=d) by (rewrite S;now destruct d,m).
 subst r. unfold part,segment. rewrite D,O. cbn [width displayed payload].
 rewrite strip_inside,keep_prefix. cbn [incoming valueOf]. rewrite map_length.
 repeat split. assert (X:length (originalUnits xs)=length xs) by apply map_length.
 rewrite <-X,O,length_app. apply plus_left.
Qed.
Definition miss xs:=
 let s:=shielded xs in let x:=peek s in let y:=peek (skipn 1 s) in
 if openMath x y then mathWidth (Nat.eqb x 36) (displayMath x y)
 else plainStep x y (negb (isEmpty (skipn 1 s))).
Lemma miss_positive xs : 0<miss xs.
Proof.
 unfold miss,mathWidth,plainStep. destruct (openMath _ _);destruct (andb _ _);apply le_n_S,le_0_n.
Qed.
Fixpoint parse fuel (xs:list UnitMask):list Part:=
 match xs,fuel with
 | [],_=>[] | _,0=>[]
 | _,S k=>match observe xs with
   | Some r=>segment xs r::parse k (skipn (width r) xs)
   | None=>map (fun c=>Keep (Glyph c)) (firstn (miss xs) (originalUnits xs))++
           parse k (skipn (miss xs) xs) end end.
Fixpoint collect fuel (xs:list UnitMask) base: list Change:=
 match xs,fuel with
 | [],_=>[] | _,0=>[]
 | _,S k=>match observe xs with
   | Some r=>change base (base+width r) (value (payload r) (displayed r))::
             collect k (skipn (width r) xs) (base+width r)
   | None=>collect k (skipn (miss xs) xs) (base+length (firstn (miss xs) (originalUnits xs))) end end.
Lemma remaining {A} n (xs:list A) fuel :
 0<n -> length xs<=S fuel -> length (skipn n xs)<=fuel.
Proof.
 intros P L. destruct n as [|n];[inversion P|]. destruct xs as [|x xs];[apply le_0_n|].
 apply le_S_n in L. eapply trans;[|exact L]. clear.
 revert n. induction xs as [|y xs IH];intros [|n];try apply le_n.
 exact (le_S _ _ (IH n)).
Qed.
Lemma copy_input s t:input (map (fun c=>Keep (Glyph c)) s++t)=map Glyph s++input t.
Proof. induction s;[reflexivity|exact (f_equal (cons (Glyph a)) IHs)]. Qed.
Lemma copy_cuts s t:forall base,
 cuts base (map (fun c=>Keep (Glyph c)) s++t)=cuts (base+length s) t.
Proof.
 induction s as [|x s IH];intro base;[now rewrite <-plus_n_O|].
 cbn [map app cuts valueOf incoming length]. rewrite IH. rewrite <-assoc. reflexivity.
Qed.
Lemma raw_tail k xs:originalUnits (skipn k xs)=skipn k (originalUnits xs).
Proof. unfold originalUnits. symmetry. apply FormulaReceipts.suffix_map. Qed.
Theorem complete fuel : forall xs, length xs<=fuel ->
 input (parse fuel xs)=map Glyph (originalUnits xs) /\
 forall base,cuts base (parse fuel xs)=collect fuel xs base.
Proof.
 induction fuel as [|fuel IH];intros [|x xs] L;try solve [inversion L|split;reflexivity].
 set (all:=x::xs). fold all in L. cbn [parse collect]. fold all.
 destruct (observe all) as [r|] eqn:E.
 - destruct (restored all E) as [A [_ [K B]]].
   assert (P:0<width r) by (rewrite <-K;apply positive).
   destruct (IH _ (@remaining _ _ all _ P L)) as [F G].
   split.
   + change (incoming (segment all r)++input (parse fuel (skipn (width r) all))=map Glyph (originalUnits all)).
     rewrite A,F,raw_tail,<-map_concat,take_drop. reflexivity.
   + intro base. destruct (restored all E) as [_ [V _]]. subst all. cbn [cuts]. rewrite V,K,G. reflexivity.
 - destruct (IH _ (@remaining _ _ all _ (miss_positive all) L)) as [F G].
   subst all. cbn beta iota. rewrite copy_input,F,raw_tail,<-map_concat,take_drop. split;[reflexivity|].
   intro base. now rewrite copy_cuts,G.
Qed.

Definition scanned read raw:=
 DelimiterCompetition.tagSource
   (DelimiterCompetition.captureInput (CallbackProgram.collect read) raw) 0 raw.
Definition proposal read raw :=
 let xs:=scanned read raw in parse (length xs) xs.
Theorem source_units read raw :
 input (proposal read raw)=map Glyph raw.
Proof.
 unfold proposal,scanned. rewrite (proj1 (complete _ (le_n _))).
 now rewrite DelimiterCompetition.original_exact.
Qed.
Theorem computed_write read raw pre post :
 let xs:=scanned read raw in let incoming:=pre++map Glyph raw++post in
 let writes:=collect (length xs) xs (length pre) in
 admit 0 (length incoming) writes=writes /\
 snd (install incoming (length incoming) writes)=pre++output (proposal read raw)++post.
Proof.
 intros xs incoming writes.
 pose proof (detached pre (proposal read raw) post) as H. cbn zeta in H.
 rewrite source_units in H. unfold proposal in H. fold xs in H.
 rewrite (proj2 (complete xs (le_n _))) in H. split;[exact (proj1 H)|]. rewrite (proj1 H) in H. exact (proj2 H).
Qed.
Theorem at_opener xs r refs prior rest :
 observe xs=Some r ->
 exists suffix, output (parse (length xs) xs)=Object (value (payload r) (displayed r))::suffix /\
 nextToken refs prior (render (value (payload r) (displayed r))++rest)=
 take (length (render (value (payload r) (displayed r)))) (Equation (displayed r) (payload r)).
Proof.
 intro E. destruct (restored xs E) as [_ [V [_ L]]].
 destruct xs as [|x xs];[discriminate|]. cbn [length parse]. rewrite E.
 exists (output (parse (length xs) (skipn (width r) (x::xs)))). split.
 - unfold output. cbn [flat_map]. unfold inserted at 1. now rewrite V.
 - exact (@write_formula refs prior (value (payload r) (displayed r)) rest).
Qed.
Theorem complete_pair read raw d m tex after refs prior tail :
 let xs:=scanned read raw in
 raw=candidate d m tex++after ->
 shielded xs=raw -> SourceLex.blank tex=false -> usable d m tex=true ->
 exists more,output (proposal read raw)=Object (value (decodePayload (trim tex)) m)::more /\
 nextToken refs prior (render (value (decodePayload (trim tex)) m)++tail)=
 take (length (render (value (decodePayload (trim tex)) m))) (Equation m (decodePayload (trim tex))).
Proof.
 intros xs R S B U. unfold proposal. fold xs.
 assert (O:originalUnits xs=raw) by apply DelimiterCompetition.original_exact.
 assert (E:observe xs=Some (item m (decodePayload (trim tex)) (mathWidth d m+length tex+mathWidth d m))).
 { unfold observe. rewrite O,S,R,(FormulaReceipts.issued_read d m tex after _ B U).
   assert (A:mathWidth d m=length (beginToken d m)) by now destruct d,m.
   unfold candidate. cbn zeta. rewrite <-!app_assoc,A,drop_prefix,keep_prefix,B. reflexivity. }
 exact (@at_opener xs _ refs prior tail E).
Qed.

(* Incoming lanes may have any structure and any number of formula
   occurrences. A literal fragment is not put back through the parser.
   A link transition, image or cell ends the current text lane. *)
Inductive Lane :=
 | Run (raw:Text) | Verbatim (raw:Text) | Image (id:nat)
 | HtmlFormula (id:nat) (v:Value) | Boundary (id:nat).
Definition splitLane read l :=
 match l with
 | Run raw=>proposal read raw
 | Verbatim raw=>map (fun c=>Keep (Glyph c)) raw
 | Image k=>[Keep (Picture k)]
 | HtmlFormula k v=>[Explicit k v]
 | Boundary k=>[Keep (Cell k)] end.
Definition unitsOf l:=match l with
 | Run s | Verbatim s=>map Glyph s
 | Image k | HtmlFormula k _=>[Picture k]
 | Boundary k=>[Cell k] end.
Definition convertLane read l:=
 match l with
 | Run raw=>output (proposal read raw)
 | HtmlFormula _ v=>[Object v]
 | _=>unitsOf l end.
Lemma observed_lane read l : input (splitLane read l)=unitsOf l.
Proof.
 destruct l;try reflexivity;[apply source_units|]. induction raw;[reflexivity|].
 exact (f_equal (cons (Glyph a)) IHraw).
Qed.
Lemma result_lane read l : output (splitLane read l)=convertLane read l.
Proof.
 destruct l;try reflexivity. induction raw;[reflexivity|].
 exact (f_equal (cons (Glyph a)) IHraw).
Qed.
Lemma compose read ls :
 input (flat_map (splitLane read) ls)=flat_map unitsOf ls /\
 output (flat_map (splitLane read) ls)=flat_map (convertLane read) ls.
Proof.
 induction ls as [|h t [A B]];[split;reflexivity|]. cbn [flat_map].
 unfold input,output in *. rewrite !concat_map. unfold input in A.
 pose proof (observed_lane read h) as L. pose proof (result_lane read h) as K. unfold input,output in L,K. now rewrite A,B,L,K.
Qed.
Theorem grid_install read ls pre post :
 let parts:=flat_map (splitLane read) ls in
 let raw:=pre++flat_map unitsOf ls++post in
 let writes:=admit 0 (length raw) (cuts (length pre) parts) in
 snd (install raw (length raw) writes)=pre++flat_map (convertLane read) ls++post /\
 flat_map markers (flat_map (convertLane read) ls)=flat_map markers (flat_map unitsOf ls).
Proof.
 intros parts raw writes. destruct (compose read ls) as [A B]. fold parts in A,B.
 split.
 - pose proof (detached pre parts post) as H. cbn zeta in H. rewrite A,B in H.
   exact (proj2 H).
 - rewrite <-B,<-A. apply cells_unchanged.
Qed.
Print Assumptions grid_install.
Print Assumptions computed_write.
Print Assumptions complete_pair.
