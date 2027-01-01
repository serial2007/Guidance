(* A Qt line separator is normalized only in the scanner's input. A
   literal separator retained by the plan is still U+2028 in the editor.
   No equality between the parser copy and the displayed units is used. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender NativeEdit Operations StringEditor Rank Balance Bridge Selection
 Restriction ScopeBoundaries InlineScope FormulaReceiptsProgram WebFormulaProgram
 ClipboardMath PasteScan WebCarriers.
Require PasteInput.
Set Implicit Arguments.

Definition normalize c:=if Nat.eqb c 8232 then 10 else c.
Definition scanLane l:=match l with Run s=>Run (map normalize s)|_=>l end.
Lemma unchanged_width l:length (unitsOf (scanLane l))=length (unitsOf l).
Proof. destruct l;try reflexivity. cbn [unitsOf scanLane]. now rewrite !map_length. Qed.
Lemma same_width ls:length (flat_map unitsOf (map scanLane ls))=length (flat_map unitsOf ls).
Proof.
 induction ls as [|l ls IH];[reflexivity|].
 cbn [map flat_map]. now rewrite !length_app,unchanged_width,IH.
Qed.
Lemma take_drop_generic {A} n (s:list A) : firstn n s++skipn n s=s.
Proof.
 revert s. induction n;intros [|c t];try reflexivity. cbn [firstn skipn app]. now rewrite IHn.
Qed.
Lemma take_size {A} n (s:list A):n<=length s -> length (firstn n s)=n.
Proof.
 revert s. induction n;intros [|c t] H;try reflexivity;try solve [inversion H].
 cbn [firstn length]. f_equal. now apply IHn,le_S_n.
Qed.
Fixpoint realOutput (raw:list Atom) (parts:list Part):list Atom :=
 match parts with []=>[]
 | a::t=>let n:=length (incoming a) in
     (match valueOf a with None=>firstn n raw | Some v=>[Object v] end)++
       realOutput (skipn n raw) t end.
Theorem observed_install parts : forall (raw pre post:list Atom) bound,
 length raw=length (input parts) -> length (pre++raw++post)<=bound ->
 let '(edge,v):=install (pre++raw++post) bound (cuts (length pre) parts) in
 length pre<=edge /\ v=pre++realOutput raw parts++post.
Proof.
 induction parts as [|a t IH];intros raw pre post bound S B.
 - destruct raw;[|discriminate]. split;[rewrite length_app in B;exact (trans (plus_left _ _) B)|reflexivity].
 - change (length raw=length (incoming a++input t)) in S. rewrite length_app in S.
   set (w:=length (incoming a)) in *. set (l:=firstn w raw). set (r:=skipn w raw).
   assert (E:l++r=raw) by apply take_drop_generic.
   assert (L:length l=w) by (apply take_size;rewrite S;apply plus_left).
   assert (R:length r=length (input t)).
   { rewrite <-E,length_app,L in S. apply (f_equal (fun n=>n-w)) in S.
     cbn beta in S. now rewrite !sub_plus in S. }
   specialize (IH r (pre++l) post bound R ltac:(rewrite <-app_assoc,(app_assoc l),E;exact B)).
   rewrite length_app,L in IH. destruct (install _ _ _) as [edge out] eqn:T.
   destruct IH as [H Q]. cbn [cuts realOutput]. fold w l r.
   assert (F:pre++raw++post=(pre++l)++r++post) by now rewrite <-app_assoc,(app_assoc l),E.
   rewrite F. destruct (valueOf a) as [v|].
   + cbn [install]. rewrite T. cbn [lo hi]. unfold w.
     rewrite (proj2 (permits _ _ _ _) (conj (le_0_n _) (conj (progress _ _) H))).
     split;[apply le_n|]. fold w. rewrite Q,<-app_assoc.
     replace (length pre+w) with (length pre+length l) by now rewrite L. rewrite exact_put. reflexivity.
   + rewrite T. split;[exact (trans (plus_left _ _) H)|]. now rewrite Q,!app_assoc.
Qed.
Definition program read lanes:=flat_map (splitLane read) (map scanLane lanes).
Definition detachedDocument read lanes:=
 let raw:=flat_map unitsOf lanes in
 let changes:=cuts 0 (program read lanes) in
 snd (install raw (length raw) (admit 0 (length raw) changes)).
Lemma units_width read lanes : length (flat_map unitsOf lanes)=length (input (program read lanes)).
Proof.
 unfold program. destruct (compose read (map scanLane lanes)) as [P _]. now rewrite P,same_width.
Qed.
Theorem from_observation read lanes :
 detachedDocument read lanes=realOutput (flat_map unitsOf lanes) (program read lanes).
Proof.
 pose proof (units_width read lanes) as U.
 set (raw:=flat_map unitsOf lanes) in *. set (parts:=program read lanes) in *.
 pose proof (@observed_install parts raw [] [] (length raw) U
     ltac:(cbn [app];rewrite append_nil;apply le_n)) as E.
 cbn [length app] in E. rewrite !append_nil in E.
 unfold detachedDocument. fold raw parts.
 rewrite all_cuts;[|apply le_n|rewrite U;apply le_n].
 destruct (install _ _ _). exact (proj2 E).
Qed.

Lemma peel_prefix {A} n (s t:list A) : n<=length s ->
 firstn n (s++t)=firstn n s /\ skipn n (s++t)=skipn n s++t.
Proof.
 revert s. induction n;intros [|x s] H;try solve [split;reflexivity|inversion H].
 cbn [app firstn skipn]. destruct (IHn s (le_S_n _ _ H)) as [E F]. now rewrite E,F.
Qed.
Lemma split_real l r : forall pre post,length pre=length (input l) ->
 realOutput (pre++post) (l++r)=realOutput pre l++realOutput post r.
Proof.
 induction l as [|a t IH];intros pre post H.
 - destruct pre;[reflexivity|discriminate].
 - change (length pre=length (incoming a++input t)) in H. rewrite length_app in H.
   set (n:=length (incoming a)) in *.
   assert (B:n<=length pre) by (rewrite H;apply plus_left).
   destruct (@peel_prefix _ n pre post B) as [E F]. cbn [app realOutput]. fold n.
   rewrite E,F,IH,app_assoc;[reflexivity|].
   pose proof (f_equal (@length Atom) (take_drop_generic n pre)) as L.
   rewrite length_app,(@take_size _ n pre B),H in L.
   apply (f_equal (fun x=>x-n)) in L. cbn beta in L. now rewrite !sub_plus in L.
Qed.
Definition delivered read l:=realOutput (unitsOf l) (splitLane read (scanLane l)).
Theorem exact_cells read lanes :
 detachedDocument read lanes=flat_map (delivered read) lanes.
Proof.
 rewrite from_observation. unfold program. induction lanes as [|l ls IH];[reflexivity|].
 cbn [map flat_map]. rewrite split_real;[now rewrite IH|].
 rewrite observed_lane,unchanged_width. reflexivity.
Qed.
Theorem literal_text read raw : delivered read (Verbatim raw)=map Glyph raw.
Proof. induction raw;[reflexivity|exact (f_equal (cons (Glyph a)) IHraw)]. Qed.
Lemma stays_text f raw parts :
 (forall v,f (Object v)=[]) -> (forall c,f (Glyph c)=[]) ->
 flat_map (f:Atom->list nat) (realOutput (map Glyph raw) parts)=[].
Proof.
 intros O G. revert raw. induction parts as [|a t IH];intro raw;[reflexivity|].
 cbn [realOutput]. rewrite concat_map,FormulaReceipts.suffix_map,IH,append_nil.
 destruct (valueOf a) as [v|].
 - cbn [flat_map]. now rewrite O.
 - rewrite FormulaReceipts.prefix_map. generalize (firstn (length (incoming a)) raw).
   intro units. induction units;[reflexivity|]. cbn [map flat_map]. now rewrite G.
Qed.
Definition visibleImage l:=match l with Image k=>[k]|_=>[] end.
Theorem unchanged_references read lanes :
 flat_map pictures (detachedDocument read lanes)=flat_map visibleImage lanes /\
 flat_map markers (detachedDocument read lanes)=flat_map markers (flat_map unitsOf lanes).
Proof.
 rewrite exact_cells. induction lanes as [|l ls [P M]];[split;reflexivity|].
 cbn [flat_map]. rewrite !concat_map,P,M. destruct l;try solve [split;reflexivity].
 - unfold delivered. cbn [unitsOf visibleImage].
   rewrite (stays_text pictures _ _ ltac:(reflexivity) ltac:(reflexivity)),
           (stays_text markers _ _ ltac:(reflexivity) ltac:(reflexivity)),text_barrier. auto.
 - rewrite literal_text. cbn [visibleImage unitsOf]. rewrite picture_barrier. auto.
Qed.
Theorem before_literal_escaping read lanes v i later refs prior tail :
 let live:=detachedDocument read (lanes++HtmlFormula i v::later) in
 live=detachedDocument read lanes++Object v::detachedDocument read later /\
 SourceMarkup.nextToken refs prior (render v++tail)=
 SourceMarkup.take (length (render v)) (SourceMarkup.Equation (display v) (body v)).
Proof. cbn zeta. rewrite !exact_cells,concat_map. split;[reflexivity|apply write_formula]. Qed.
Print Assumptions from_observation.
Print Assumptions unchanged_references.
Print Assumptions before_literal_escaping.

(* The split condition is the conjunction extracted from WebFormula::plan.
   A change in color or font size does not end a lane. Each object and
   each independently tagged source has its own coordinate. *)
Inductive Fragment :=
 | TextFragment (code fixed literal:bool) (link face:nat) (data:Text)
 | InlineImage (id:nat) (embedded:option Value)
 | CellEdge (id:nat).
Definition flush pending tail:=match pending with []=>tail|_=>Run pending::tail end.
Fixpoint plan pending link (chunks:list Fragment) :=
 match chunks with
 | []=>flush pending []
 | TextFragment code fixed literal href _ s::t=>
   if convert code fixed false literal (Nat.eqb link href)
   then plan (pending++s) href t
   else flush pending (if orb (orb code fixed) literal
                      then Verbatim s::plan [] href t else plan s href t)
 | InlineImage k value_::t=>
   flush pending ((match value_ with Some v=>HtmlFormula k v|None=>Image k end)::plan [] 0 t)
 | CellEdge k::t=>flush pending (Boundary k::plan [] 0 t) end.
Definition observations f:=match f with
 | TextFragment _ _ _ _ _ s=>map Glyph s | InlineImage k _=>[Picture k] | CellEdge k=>[Cell k] end.
Lemma flushed s t : flat_map unitsOf (flush s t)=map Glyph s++flat_map unitsOf t.
Proof. destruct s;reflexivity. Qed.
Theorem plan_positions chunks : forall s link,
 flat_map unitsOf (plan s link chunks)=map Glyph s++flat_map observations chunks.
Proof.
 induction chunks as [|[code fixed literal href face raw|k [v|]|k] t IH];intros s link.
 - exact (flushed s []).
 - cbn [plan]. destruct (convert _ _ _ _ _).
   + rewrite IH,map_concat,<-app_assoc. reflexivity.
   + rewrite flushed. destruct (orb _ _);cbn [flat_map unitsOf observations];rewrite IH;reflexivity.
 - cbn [plan]. rewrite flushed. cbn [flat_map]. now rewrite IH.
 - cbn [plan]. rewrite flushed. cbn [flat_map]. now rewrite IH.
 - cbn [plan]. rewrite flushed. cbn [flat_map]. now rewrite IH.
Qed.
Theorem style_split a b c d link tail pre :
 plan pre link (TextFragment false false false link a c::TextFragment false false false link b d::tail)=
 plan pre link (TextFragment false false false link a (c++d)::tail).
Proof.
 cbn [plan]. rewrite self_equal. unfold convert,PasteFormulaKernel.lane.
 cbn [andb negb]. now rewrite app_assoc.
Qed.
Theorem paired_cells read a b i left right :
 let fragments:=TextFragment false false false 0 a left::CellEdge i::
                 TextFragment false false false 0 b right::[] in
 detachedDocument read (plan [] 0 fragments)=
 detachedDocument read (flush left [])++Cell i::detachedDocument read (flush right []).
Proof. cbn zeta. rewrite !exact_cells. destruct left,right;cbn [plan flush flat_map convert PasteFormulaKernel.lane Nat.eqb andb negb map app];rewrite ?append_nil;try reflexivity. Qed.
Theorem unchanged_code read a link raw t :
 detachedDocument read (plan [] 0 (TextFragment true false false link a raw::t))=
 map Glyph raw++detachedDocument read (plan [] link t).
Proof.
 rewrite !exact_cells. change
 (delivered read (Verbatim raw)++flat_map (delivered read) (plan [] link t)=map Glyph raw++flat_map (delivered read) (plan [] link t)).
 now rewrite literal_text.
Qed.
Definition commitPlan captured notices live read chunks before old after :=
 let payload:=detachedDocument read (plan [] 0 chunks) in
 if PasteInput.current captured notices live then
 match payload with []=>before++old++after | _=>before++payload++after end
 else before++old++after.
Theorem delivered_grid captured notices live read chunks before old after :
 let lanes:=plan [] 0 chunks in let raw:=flat_map observations chunks in
 let payload:=detachedDocument read lanes in
 let now:=commitPlan captured notices live read chunks before old after in
 flat_map markers payload=flat_map markers raw /\
 flat_map pictures payload=flat_map visibleImage lanes /\
 ((PasteInput.atDestination captured live /\ PasteInput.liveSince notices=true /\ payload<>[] /\
   now=before++flat_map (delivered read) lanes++after) \/ now=before++old++after).
Proof.
 intros lanes raw payload now. destruct (unchanged_references read lanes) as [I M].
 split.
 - unfold lanes in M. rewrite plan_positions in M. exact M.
 - split;[exact I|]. unfold now,commitPlan. fold lanes payload.
   destruct (PasteInput.current _ _ _) eqn:V;[|auto].
   apply PasteInput.target_iff in V as [L T].
   pose proof (exact_cells read lanes) as E. fold payload in E. rewrite <-E.
   destruct payload;[auto|]. left. split;[exact T|]. split;[exact L|]. split;[discriminate|reflexivity].
Qed.
Print Assumptions style_split.
Print Assumptions paired_cells.
Print Assumptions delivered_grid.
