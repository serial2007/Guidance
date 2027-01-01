(* The caller of inlineDamage supplies CJK-adjusted parser input. Native
   byte offsets may move, while the repair reducer addresses original
   physical row numbers. Prove the translation without a length oracle. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Bridge Selection Restriction Damage Reload ScopeBoundaries SourceLex InlineProgram InlineScope
 CallbackProgram CallbackRows ParserBytesProgram ParserBytes ParserPositions
 BoundaryProgram BoundaryRanges.
Require Import MathProgram.
Require EscapeEvents EscapeOwnership EscapeProgram GridCommand.

Fixpoint countIf {A} (f:A->bool) s:=match s with []=>0|x::t=>if f x then S (countIf f t) else countIf f t end.
Definition lf t:=match (t:option nat) with Some c=>Nat.eqb LF c|None=>false end.
Lemma lf_byte c:lf (ascii c)=Nat.eqb LF c.
Proof.
 unfold ascii. destruct (Nat.ltb _ _) eqn:P;[reflexivity|].
 destruct (Nat.eqb _ _) eqn:E;[apply eqb_true in E;subst;discriminate|reflexivity].
Qed.
Lemma one_packet p c : countIf lf (map asAscii (slots p c))=if Nat.eqb LF c then 1 else 0.
Proof.
 unfold slots. destruct (Nat.eqb LF c) eqn:E.
 - apply eqb_true in E. subst. reflexivity.
 - destruct (increment c) as [|[|n]];[reflexivity| |];
    cbn [map countIf asAscii];now rewrite lf_byte,E.
Qed.
Lemma count_app {A} (f:A->bool) a b:
 countIf f (a++b)=countIf f a+countIf f b.
Proof. induction a;[reflexivity|]. cbn [countIf app]. now rewrite IHa;destruct (f _). Qed.
Lemma byte_count s:forall p,countIf lf (plain s p)=feeds s.
Proof.
 unfold plain,feeds. induction s as [|c t IH];intro p;[reflexivity|].
 cbn [walk countIf SourceLex.countIf]. rewrite map_concat,count_app,one_packet,IH. now destruct (Nat.eqb _ _).
Qed.
Lemma logical_count s:countIf lf (map ascii s)=feeds s.
Proof.
 unfold feeds. induction s;[reflexivity|]. cbn [map countIf SourceLex.countIf]. now rewrite lf_byte,IHs.
Qed.
Lemma line_count s:bounded s ->feeds (encode s)=feeds s.
Proof. intro B. rewrite <-(byte_count _ 0),every_position by exact B. apply logical_count. Qed.
Lemma first_count s:forall p,length (CallbackProgram.starts p s)=feeds s.
Proof.
 unfold feeds. induction s;intro p;[reflexivity|]. cbn [CallbackProgram.starts countIf SourceLex.countIf].
 assert (K:Nat.eqb a LF=Nat.eqb LF a).
 { destruct (Nat.eqb a LF) eqn:A,(Nat.eqb LF a) eqn:B;try reflexivity;
   [apply eqb_true in A|apply eqb_true in B];subst;discriminate. }
 rewrite K. destruct (Nat.eqb LF a);cbn [length];try rewrite IHs;reflexivity.
Qed.
Lemma join_bound x y:bounded (x++y) <->bounded x /\ bounded y.
Proof. induction x;cbn [bounded app];[tauto|rewrite IHx;tauto]. Qed.
Lemma bounded_wire s t: Annotated s t -> bounded s ->bounded t.
Proof.
 intro H. induction H;[auto|]. rewrite !join_bound. intros [P T]. split;[exact P|].
 split;[destruct e;repeat split;apply le_bool;reflexivity|apply IHAnnotated,T].
Qed.
Theorem original_rows s marks : bounded s ->
 let wire:=decorated s marks in
 let bytes:=encode wire in
 length (CallbackProgram.starts 0 bytes)=feeds s /\
 (forall pre c post,s=pre++c::post -> c<128 ->
  exists left right,wire=left++c::right /\
  length (CallbackProgram.starts 0 (encode left))=feeds pre /\
  byteFor bytes (length left)=length (encode left) /\
  skipn (length (encode left)) bytes=c::encode right).
Proof.
 intros B wire bytes. pose proof (bounded_wire _ _ (proj1 (one_field s marks)) B) as U.
 split.
 - unfold bytes,wire. rewrite first_count,(line_count _ U). apply one_field.
 - intros pre c post E Q. destruct (inherited_columns s marks _ _ _ E) as [l [r [R [L _]]]].
   rewrite R in U. apply join_bound in U as [U _].
   exists l,r. unfold bytes,wire. rewrite R. split;[reflexivity|]. split.
   + now rewrite first_count,line_count by exact U.
   + destruct (@exact_position l c r U Q) as [_ [A C]]. rewrite A in C. auto.
Qed.

Lemma clip p n z :p<=z ->p+Nat.min n (z-p)<=z.
Proof.
 intro L. pose proof (plus_both (le_n p) (GridCommand.min_upper n (z-p))) as H.
 now rewrite (split_order _ _ (proj1 (le_bool _ _) L)) in H.
Qed.
Theorem clipped_diagnostic bytes depth kind p n r:
 receive bytes depth kind p n=Some r ->
 let part:=literalPart bytes p n (rowEnd r) in
 rowBegin r<=p /\ p+length part<=rowEnd r /\ p+length part<=length bytes /\
 (kind=NormalText ->
 EscapeEvents.quoted (selected bytes (rowBegin r) (p-rowBegin r)) (peek (skipn p bytes)) n=false ->
 EscapeEvents.normal r bytes=map (fun c=>EscapeProgram.Unit (rowBegin r) c true false) part).
Proof.
 intro R. destruct (source_slice _ _ _ _ _ _ R) as [_ [N [X [Y [Z [P [C _]]]]]]].
 intro part. assert (A:Nat.min n (rowEnd r-p)<=n).
 { clear. generalize (rowEnd r-p). induction n;intros [|m];cbn;auto using le_0_n,le_n,le_n_S. }
 assert (K:length part=Nat.min n (rowEnd r-p)).
 { unfold part,literalPart,selected. apply keep_length.
   rewrite consumed by (apply le_bool;exact (trans (plus_left _ _) X)).
   apply le_bool. eapply trans;[exact A|]. apply le_bool,suffix_fits,le_bool,X. }
 split;[exact Y|]. rewrite K. split.
 - apply clip. exact (trans (le_S _ _ (le_n _)) Z).
 - split;[exact (trans (plus_both (le_n _) A) X)|].
   intros _ Q. unfold EscapeEvents.normal. now rewrite P,C,Q.
Qed.
Print Assumptions original_rows.
Print Assumptions clipped_diagnostic.
