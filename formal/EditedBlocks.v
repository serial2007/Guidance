(* Each grant is interpreted against the old input. Qt can supply arbitrary
   replacement text. It cannot supply any part of a retained interval. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native NativeEdit Rendering Operations Selection
 StringEditor Rank Balance Reload SourceCall SourceCallProgram Origins
 BlockWriteProgram EditedProgram Outside Proposal Damage.

Fixpoint interpretation old cursor (bs:list OwnerValue) :=
 match bs with
 | []=>Tail (skipn cursor old)
 | (a,z,v)::rest=>
    Change (selected old cursor (a-cursor)) (selected old a (z-a)) v
      (interpretation old z rest)
 end.
Fixpoint authorizedBy (allow:nat->nat->bool) (bs:list OwnerValue) :=
 match bs with
 | []=>True
 | (a,z,_)::rest=>allow a (z-a)=true /\ authorizedBy allow rest
 end.
Lemma no_stale limit n x y d r s bs ds rs total :
 freezeLoop limit n x y d r s bs=Some (ds,rs,total) ->
 d=false /\ r=false /\ s=true.
Proof.
 revert x y ds rs total. induction bs as [|[[a z] v] rest IH];intros x y ds rs total.
 - cbn [freezeLoop]. unfold frozenEnd. destruct (room _ _ _ _),d,r,s;intuition discriminate.
 - cbn [freezeLoop]. destruct (andb _ _);[|discriminate].
   destruct (freezeLoop _ _ _ _ _ _ _ _) as [[[t u] k]|] eqn:E;[|discriminate].
   intro. eapply IH;exact E.
Qed.

Theorem freeze_exact (old:Text) limit bs allow :
 authorizedBy allow bs -> forall x y ds rs total,
 Nat.leb x (length old)=true ->
 freezeLoop limit (length old) x y false false true bs=Some (ds,rs,total) ->
 let p:=interpretation old x bs in
 before p=skipn x old /\ scoped allow x p /\ planChanges x p=ds /\
 planRuns x y p=rs /\ total=y+length (after p).
Proof.
 induction bs as [|[[a z] v] rest IH]; intros A x y ds rs total L.
 - cbn [freezeLoop]. destruct (frozenEnd _ _ _ _ _ _);[discriminate|].
   intro H. injection H as H J K. subst. cbn [interpretation before after planRuns planChanges scoped].
   rewrite consumed by exact L. auto.
 - destruct A as [Grant G]. cbn [freezeLoop].
   destruct (andb _ _) eqn:OK;[|discriminate].
   apply andb_iff in OK as [O _]. unfold BlockWriteProgram.ordered in O.
   apply andb_iff in O as [O Z]. apply andb_iff in O as [X D].
   assert (B:Nat.leb a z=true).
   { apply le_bool. apply le_bool in D. exact (trans (le_S _ _ (le_n a)) D). }
   pose proof (split_order x a X) as P. pose proof (split_order a z B) as Q.
   assert (K:length (selected old x (a-x))=a-x).
   { apply selected_size. rewrite P. exact (leb_chain _ _ _ B Z). }
   assert (R:length (selected old a (z-a))=z-a) by (apply selected_size;now rewrite Q).
   destruct (freezeLoop _ _ _ _ _ _ _ _) as [[[t u] k]|] eqn:E;[|discriminate].
   intro H. injection H as H J W. subst ds rs total.
   destruct (IH G _ _ _ _ _ Z E) as [S [T [C [F U]]]].
   cbn [interpretation before after scoped planChanges planRuns].
   rewrite !length_app,K,R,P,Q,S,C,<-assoc,F.
   split.
   + pose proof (concat_skipn old a (z-a)) as UZ. rewrite Q in UZ. rewrite <-UZ.
     pose proof (concat_skipn old x (a-x)) as M.
     now rewrite P in M.
   + repeat split;try assumption. now rewrite U,<- !assoc.
Qed.

(* Use the exact intervals emitted by the owner walk. No caller gets to
   widen a grant, even to an identical occurrence elsewhere in the file. *)
Fixpoint permitsBlock (bs:list OwnerValue) p n :=
 match bs with
 | []=>false
 | (a,z,_)::rest=>orb (andb (Nat.eqb p a) (Nat.eqb n (z-a))) (permitsBlock rest p n)
 end.
Lemma own_ranges bs : authorizedBy (permitsBlock bs) bs.
Proof.
 assert (L:forall tail prefix, authorizedBy (permitsBlock (prefix++tail)) tail).
 { induction tail as [|[[a z] v] tail IH];intro prefix;[exact I|].
   split.
   - clear IH. induction prefix as [|[[b c] w] prefix J].
     + cbn [app permitsBlock]. now rewrite !self_equal.
     + cbn [app permitsBlock] in *. rewrite J. now destruct (andb _ _).
   - pose proof (IH (prefix++[(a,z,v)])) as H. now rewrite <-app_assoc in H. }
 exact (L bs []).
Qed.
Theorem local_write (old:Text) limit bs ds rs total doc rev stable :
 freezeLoop limit (length old) 0 0 doc rev stable bs=Some (ds,rs,total) ->
 let p:=interpretation old 0 bs in
 before p=old /\ planRuns 0 0 p=rs /\
 (NativeEdit.legal old 0 p ->
   spellFrozen old (Some total) ds=Some (after p)) /\
 (forall i, i<length old -> outside (permitsBlock bs) i ->
    exists j, relocate p i=Some j /\ j<total /\ get (after p) j=get old i).
Proof.
 intro H. destruct (no_stale _ _ _ _ _ _ _ _ _ _ _ H) as [-> [-> ->]].
 destruct (freeze_exact old limit bs _ (own_ranges bs) 0 0 ds rs total eq_refl H)
    as [B [G [C [F U]]]].
 intro p. fold p in B,G,C,F,U. change (before p=old) in B.
 split;[exact B|]. split;[exact F|]. split.
 - intro Q. apply spelling_contract. exists p. repeat split;auto.
 - intros i L O. rewrite U,<-B. cbn [Nat.add].
   exact (@pointwise p (permitsBlock bs) 0 i G (eq_ind_r (fun t=>i<length t) L B) O).
Qed.
Print Assumptions no_stale.
Print Assumptions freeze_exact.
Print Assumptions local_write.

(* Empty gaps from cursor motion or layout do not trigger an export. An
   insertion at the edge still has to lie inside BOTH coordinate spaces. *)
Theorem receipt_inside a z p q l r i j :
 andb (edited a z p q) (andb (inside a z l r) (inside p q i j))=true <->
 (a<z \/ p<q) /\ l<=a /\ a<=z /\ z<=r /\ i<=p /\ p<=q /\ q<=j.
Proof.
 unfold edited,inside. split.
 - intro H. apply andb_iff in H as [C D]. apply andb_iff in D as [X Y].
   apply andb_iff in X as [X R]. apply andb_iff in X as [L A].
   apply andb_iff in Y as [Y J]. apply andb_iff in Y as [I P].
   split.
   + destruct (Nat.ltb a z) eqn:E;[left;apply le_bool,E|right;apply le_bool,C].
   + repeat split;apply le_bool;assumption.
 - intros [C [L [A [R [I [P J]]]]]]. apply andb_iff. split.
   + destruct C as [C|C];apply le_bool in C;unfold Nat.ltb;rewrite C;[reflexivity|now destruct (Nat.leb (S a) z)].
   + repeat (apply andb_iff;split);apply le_bool;assumption.
Qed.

Lemma room_bound limit used keep value :
 room limit used keep value=true -> used+(keep+value)<=limit.
Proof.
 unfold room. intro H. apply andb_iff in H as [U V]. apply andb_iff in U as [U K].
 apply le_bool,add_within;[exact U|]. now apply add_within.
Qed.
Theorem packed_bound limit n x y d r s bs ds rs total :
 freezeLoop limit n x y d r s bs=Some (ds,rs,total) -> total<=limit.
Proof.
 revert x y ds rs total. induction bs as [|[[a z] v] rest IH];intros x y ds rs total.
 - cbn [freezeLoop]. unfold frozenEnd. destruct (room limit y (n-x) 0) eqn:R;[|discriminate].
   destruct d,r,s;try discriminate. intro H. injection H as _ _ H. subst total.
   pose proof (room_bound _ _ _ _ R) as L. now rewrite <-plus_n_O in L.
 - cbn [freezeLoop]. destruct (andb _ _);[|discriminate].
   destruct (freezeLoop _ _ _ _ _ _ _ _) as [[[t u] k]|] eqn:E;[|discriminate].
   intro H. injection H as _ _ H. subst total. eapply IH;exact E.
Qed.
Print Assumptions receipt_inside.
Print Assumptions packed_bound.

Lemma submission_checked old p : forall x acc out,
 submitAll old x p acc=Some out -> NativeEdit.legal old x p.
Proof.
 induction p as [tail|keep gone v rest IH];intros x acc out;[now intros|].
 cbn [submitAll NativeEdit.legal].
 destruct (nativeReplace _ _ _ _ _) as [new|] eqn:N;[|rewrite poisoned_plan;discriminate].
 intro S. unfold nativeReplace in N. destruct acc as [[cursor written]|];[|discriminate].
 destruct (permits _ _ _ _) in N;[|discriminate].
 destruct (seam _ _) eqn:A in N;[|discriminate].
 destruct (seam _ _) eqn:B in N;[|discriminate].
 split;[exact A|]. split;[exact B|]. eapply IH;exact S.
Qed.

(* In particular, no well-formedness premise on a Qt value or on the
   caller's boundaries is necessary to conclude safety on success. *)
Theorem frozen_result (old:Text) limit bs ds rs total d r s result :
 freezeLoop limit (length old) 0 0 d r s bs=Some (ds,rs,total) ->
 let p:=interpretation old 0 bs in
 (spellFrozen old (Some total) ds=Some result <->
    NativeEdit.legal old 0 p /\ result=after p).
Proof.
 intro H. destruct (no_stale _ _ _ _ _ _ _ _ _ _ _ H) as [-> [-> ->]].
 destruct (freeze_exact old limit bs _ (own_ranges bs) 0 0 ds rs total eq_refl H)
    as [B [G [C [F U]]]].
 intro p. fold p in B,G,C,F,U. change (before p=old) in B.
 unfold spellFrozen. rewrite <-C,planned_spelling.
 split.
 - destruct (submitAll _ _ _ _) as [out|] eqn:T;[|discriminate].
   destruct (Nat.eqb _ _);[|discriminate]. intro K. injection K as K. subst out.
   pose proof (submission_checked _ _ _ _ _ T) as A. split;[exact A|].
   rewrite <-B in A,T. rewrite (native_all_edits _ A) in T. now injection T.
 - intros [L ->]. rewrite <-B in L |- *. rewrite (native_all_edits _ L),U.
   cbn [Nat.add]. now rewrite self_equal.
Qed.
Print Assumptions frozen_result.
