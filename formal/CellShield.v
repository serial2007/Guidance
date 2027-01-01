(* A protected code cell occupies exactly as many UTF-16 units but may
   have a completely different UTF-8 byte length. Run the callback reader
   on the masked row and recover the data from the original, by rank. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Bridge Selection Restriction Damage Reload ScopeBoundaries InlineProgram InlineScope
 MathProgram MathScope MathKernel SourceLex SourceMarkup FormulaWriterProgram
 FormulaReceiptsProgram FormulaReceipts DelimiterCompetition CellShieldProgram.
Require SeamReparse CallbackProgram CallbackRows ParserBytesProgram ParserBytes
 ParserPositions HtmlProgram LocationLoop DelimiterCuts StyledCodeField CodeCell.

Lemma concat {A B} (f:A->list B) xs ys:
 flat_map f (xs++ys)=flat_map f xs++flat_map f ys.
Proof. induction xs;[reflexivity|]. cbn [flat_map app]. now rewrite IHxs,app_assoc. Qed.
Lemma width_same x:length (painted x)=length (body x).
Proof. unfold painted. destruct (cellOpaque _);[apply map_length|reflexivity]. Qed.
Lemma aligned xs:length (flat_map prepared xs)=length (flat_map original xs).
Proof.
 induction xs as [|x xs IH];[reflexivity|].
 cbn [flat_map]. unfold prepared,original in *. rewrite !length_app,width_same,IH. reflexivity.
Qed.
Lemma whole_size xs tail:length (syntaxRow xs tail)=length (row xs tail).
Proof. unfold syntaxRow,row. now rewrite !length_app,aligned. Qed.

Lemma drop_prior xs:forall rest base size pos,
 base+length (flat_map original xs)<=pos ->
 owner pos size (boundaries (xs++rest) base)=
 owner pos size (boundaries rest (base+length (flat_map original xs))).
Proof.
 induction xs as [|x xs IH];intros rest base size pos L.
 - cbn [app length flat_map]. now rewrite <-plus_n_O.
 - cbn [app flat_map boundaries] in *. unfold original in *. rewrite !length_app,!assoc in L|-*.
   set (b:=limits base x). assert (B:stop b<=pos) by exact (trans (plus_left _ _) L).
   destruct (Nat.ltb (first b) (stop b)).
   + cbn [owner]. rewrite (proj1 (le_bool _ _) B). exact (IH _ _ _ _ L).
   + exact (IH _ _ _ _ L).
Qed.
Definition earlier xs f:=flat_map original xs++gap f.
Definition physical xs f:=flat_map prepared xs++gap f.
Lemma same_rank xs f : length (physical xs f)=length (earlier xs f).
Proof. unfold physical,earlier. now rewrite !length_app,aligned. Qed.
Lemma reach_field xs f rest size k:k<length (body f) ->
 owner (length (earlier xs f)+k) size (boundaries (xs++f::rest) 0)=
 span (length (earlier xs f)) (length (earlier xs f)+length (body f)) (cellOpaque (body f)).
Proof.
 intro K. unfold earlier. rewrite length_app.
 rewrite drop_prior by (cbn [Nat.add];eapply trans;apply plus_left).
 set (a:=length (flat_map original xs)+length (gap f)).
 change (owner (a+k) size (boundaries (f::rest) (length (flat_map original xs)))=
    span a (a+length (body f)) (cellOpaque (body f))).
 cbn [boundaries limits first stop]. fold a.
 assert (B:a+k<a+length (body f)) by (unfold lt;rewrite plus_n_Sm;apply plus_both;[constructor|exact K]).
 assert (P:a<a+length (body f)) by exact (trans (le_n_S _ _ (plus_left _ _)) B).
 apply le_bool in P. change (Nat.ltb a (a+length (body f))=true) in P. rewrite P.
 cbn [owner first stop]. destruct (Nat.leb (a+length (body f)) (a+k)) eqn:T.
 - apply le_bool in T. exfalso. exact (no_cycle (trans B T)).
 - rewrite not_beyond_start. cbn [limits stop]. fold a. now rewrite T.
Qed.
Lemma row_at xs f rest tail:
 row (xs++f::rest) tail=earlier xs f++body f++row rest tail /\
 syntaxRow (xs++f::rest) tail=physical xs f++painted f++syntaxRow rest tail.
Proof.
 unfold row,syntaxRow,earlier,physical. rewrite !concat.
 cbn [flat_map]. unfold prepared,original. now rewrite <-!app_assoc.
Qed.
Definition projected read fields tail:=
 HtmlProgram.applyMask (nativeShield (CallbackProgram.collect read) (syntaxRow fields tail)).
Definition scan read fields tail p:=
 atPosition (boundaries fields 0) (row fields tail) (projected read fields tail) p.
Theorem code_never_emits read xs f rest tail k:
 cellOpaque (body f)=true -> k<length (body f) ->
 scan read (xs++f::rest) tail (length (earlier xs f)+k)=None.
Proof. intros O K. unfold scan,atPosition. rewrite reach_field by exact K. cbn [opaque]. now rewrite O. Qed.
Lemma styled lang css data :cellOpaque (StyledCodeField.styledField lang css data)=true.
Proof.
 unfold StyledCodeField.styledField,cellOpaque. destruct css.
 - unfold CodeCell.writeField. rewrite (proj1 (every_native_code_field lang data false false)). reflexivity.
 - now rewrite StyledCodeField.marked_read.
Qed.
Theorem code_exclusion read xs gap_ lang css data rest tail k :
 let f:=field gap_ (StyledCodeField.styledField lang css data) in
 k<length (body f) ->
 scan read (xs++f::rest) tail (length (earlier xs f)+k)=None.
Proof. intros f K. apply code_never_emits;[apply styled|exact K]. Qed.

Lemma window_read read fields tail i n:
 let w:=SeamReparse.window read (syntaxRow fields tail) i n in
 originalUnits w=selected (syntaxRow fields tail) i n /\
 shielded w=selected (projected read fields tail) i n.
Proof.
 intros w. unfold w,SeamReparse.window,SeamReparse.tape,projected,selected. split.
 - unfold originalUnits. rewrite <-prefix_map,<-suffix_map.
   now rewrite (original_exact _ 0 _).
 - rewrite <-native_projection. unfold shielded. now rewrite <-prefix_map,<-suffix_map.
Qed.
Lemma same_focus xs f rest tail pre t:
 cellOpaque (body f)=false -> body f=pre++t ->
 let p:=length (earlier xs f)+length pre in
 selected (row (xs++f::rest) tail) p (length t)=t /\
 selected (syntaxRow (xs++f::rest) tail) p (length t)=t.
Proof.
 intros E F p. destruct (row_at xs f rest tail) as [O T].
 unfold p. rewrite O,T. unfold painted. rewrite E,F. split.
 - rewrite <-length_app,<-app_assoc,(app_assoc (earlier xs f) pre). apply copy_exact.
 - rewrite <-(same_rank xs f),<-length_app,<-app_assoc,(app_assoc (physical xs f) pre).
   apply copy_exact.
Qed.

Theorem same_lane read xs f rest tail pre t :
 body f=pre++t -> t<>[] ->
 let p:=length (earlier xs f)+length pre in let all:=xs++f::rest in
 scan read all tail p=
 if cellOpaque (body f) then None
 else SeamReparse.measured read (syntaxRow all tail) p (length t).
Proof.
 intros B T p all. assert (K:length pre<length (body f)).
 { rewrite B,length_app. destruct t;[contradiction|]. cbn [length]. rewrite <-plus_n_Sm.
   apply le_n_S,plus_left. }
 unfold scan,atPosition,all,p. rewrite reach_field by exact K. cbn [opaque stop].
 destruct (cellOpaque _) eqn:E;[reflexivity|].
 assert (Z:length (earlier xs f)+length (body f)-(length (earlier xs f)+length pre)=length t).
 { now rewrite B,length_app,assoc,sub_plus. }
 rewrite Z. unfold SeamReparse.measured. cbv zeta.
 destruct (window_read read (xs++f::rest) tail p (length t)) as [A S].
 unfold p in A,S. rewrite A,S. destruct (same_focus xs f rest tail pre t E B) as [X Y].
 cbv zeta in X,Y. now rewrite X,Y.
Qed.

Definition gated read wire p x :=
 let obs:=captureInput (CallbackProgram.collect read) wire in
 let q:=length (ParserBytesProgram.encode (firstn p wire)) in
 byteAt obs p=q /\
 skipn q (inputBytes obs)=x::ParserBytesProgram.encode (skipn (S p) wire) /\
 exists e depth kind pos count,
 DelimiterCuts.In (CallbackProgram.Characters kind pos count)
  (CallbackProgram.delivered (CallbackProgram.parse read (inputBytes obs))) /\
 CallbackProgram.receive (inputBytes obs) depth kind pos count=Some e /\
 exposes (length (inputBytes obs)) q e=true.

Lemma seek obs l:forall i t,skipn (length l) (tagSource obs i (l++t))=tagSource obs (i+length l) t.
Proof.
 induction l;intros i t;[cbn [length];now rewrite <-plus_n_O|].
 cbn [app length tagSource skipn]. rewrite IHl,<-plus_n_Sm. reflexivity.
Qed.
Lemma gated_at read l c tail size r :
 ParserBytes.bounded l ->
 SeamReparse.measured read (l++c::tail) (length l) size=Some r ->
 gated read (l++c::tail) (length l) c.
Proof.
 intros L E. unfold SeamReparse.measured,SeamReparse.window,SeamReparse.tape in E.
 rewrite seek in E. destruct size;[discriminate|].
 set (obs:=captureInput (CallbackProgram.collect read) (l++c::tail)) in *.
 set (rest:=firstn size (tagSource obs (S (length l)) tail)).
 change (issue (originalUnits (view obs (length l) c::rest))
        (shielded (view obs (length l) c::rest))=Some r) in E.
 set (next:=peek (shielded rest)).
 assert (H:openMath (syntax (view obs (length l) c)) next=true).
 { unfold issue in E. cbv zeta in E. cbn [shielded map skipn peek] in E.
   destruct (openMath _ _) eqn:O;[reflexivity|].
   pose proof (nonmath _ _ O) as N. rewrite O in N. destruct (leading _ _ _);try discriminate;contradiction. }
 destruct (event_needed _ _ _ _ H) as [e [I [X _]]].
 unfold view,syntax in H. cbn [unit markupRegion literalRegion] in H.
 destruct (literal_unchanged _ _ _ _ H) as [_ B].
 destruct (@ParserPositions.exact_position l c tail L B) as [_ [P Q]].
 change (byteAt obs (length l)=length (ParserBytesProgram.encode l)) in P.
 change (skipn (byteAt obs (length l)) (inputBytes obs)=c::ParserBytesProgram.encode tail) in Q.
 unfold gated. rewrite keep_prefix. cbv zeta. fold obs.
 replace (skipn (S (length l)) (l++c::tail)) with tail
   by (rewrite skip_next,drop_prefix;reflexivity).
 rewrite P in Q,X. split;[exact P|]. split;[exact Q|].
 destruct (CallbackRows.no_fabricated_event read (inputBytes obs) e I) as [depth [kind [a [n [C D]]]]].
 exists e,depth,kind,a,n. exact (conj C (conj D X)).
Qed.

Lemma join_bound a b : ParserBytes.bounded (a++b) <-> ParserBytes.bounded a /\ ParserBytes.bounded b.
Proof. induction a as [|c t IH];cbn [app ParserBytes.bounded];[tauto|]. rewrite IH. tauto. Qed.
Lemma masked_bound xs :ParserBytes.bounded (flat_map original xs) ->
 ParserBytes.bounded (flat_map prepared xs).
Proof.
 induction xs as [|h t IH];[auto|]. cbn [flat_map]. unfold prepared,original in *.
 rewrite !join_bound. intros [[L B] T]. split;[|apply IH,T]. split;[exact L|].
 unfold painted. destruct (cellOpaque _);[|exact B].
 clear. induction (body h);[constructor|]. split;[apply le_bool;reflexivity|assumption].
Qed.
Theorem cell_delivery read xs f rest tail pre c t r :
 let all:=xs++f::rest in let src:=row all tail in
 let wire:=syntaxRow all tail in let before:=earlier xs f++pre in
 let p:=length before in
 ParserBytes.bounded src -> body f=pre++c::t -> scan read all tail p=Some r ->
 cellOpaque (body f)=false /\ width r<=length (c::t) /\
 gated read wire p c /\
 exists d text suffix,
   c::t=candidate d (displayed r) text++suffix /\
   payload r=decodePayload (trim text) /\
   DelimiterCuts.complete (LocationLoop.object p (p+width r)) src before
     (candidate d (displayed r) text) (suffix++row rest tail).
Proof.
 intros all src wire before p Valid Field E.
 assert (P:p=length (earlier xs f)+length pre) by apply length_app.
 rewrite P in E. unfold all in E.
 rewrite (same_lane read xs f rest tail pre (c::t) Field ltac:(discriminate)) in E.
 destruct (cellOpaque _) eqn:O;[discriminate|]. split;[reflexivity|].
 fold all wire in E. rewrite <-P in E.
 pose proof (@SeamReparse.bounded_receipt read wire p (length (c::t)) r E) as [_ [K _]].
 split;[exact K|].
 destruct (row_at xs f rest tail) as [A B]. unfold painted in B. rewrite O,Field in B.
 rewrite Field,<-app_assoc,(app_assoc (earlier xs f) pre) in A.
 rewrite <-app_assoc,(app_assoc (physical xs f) pre) in B. fold all src before in A. fold all wire in B.
 split.
 - rewrite A in Valid. apply join_bound in Valid as [V _]. unfold before,earlier in V. rewrite !join_bound in V.
   assert (Q:p=length (physical xs f++pre)) by now rewrite length_app,same_rank,P.
   rewrite B,Q in E|-*. eapply gated_at;[|exact E].
   unfold physical. rewrite !join_bound. intuition;apply masked_bound;tauto.
 - unfold SeamReparse.measured in E. cbv zeta in E.
   destruct (@receipt_owner _ _ E) as [d [m [data [text [u [suffix [_ [R [_ [_ [_ W]]]]]]]]]]].
   pose proof (proj1 (window_read read all tail p (length (c::t)))) as V.
   fold wire in V. rewrite B in V. replace p with (length (physical xs f++pre)) in V
    at 2 by now rewrite length_app,same_rank,P.
   rewrite copy_exact in V. rewrite <-B in V. fold wire in R. rewrite V in R.
   subst r. exists d,text,suffix. cbn [payload displayed width]. split;[exact R|]. split;[reflexivity|].
   rewrite A,R,<-app_assoc.
   set (value:=candidate d m text). assert (N:value<>[]) by (unfold value,candidate;now destruct d,m).
   exact (@DelimiterCuts.translate_and_replace [] before value (suffix++row rest tail) N).
Qed.
Print Assumptions code_exclusion.
Print Assumptions cell_delivery.
