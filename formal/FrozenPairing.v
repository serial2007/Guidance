(* The transaction and the local re-pairing reader consume the same
   ordered changes. Both interpretations start on the immutable source.
   Authoring the owner list is a separate obligation. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Native StringEditor NativeEdit Selection
  Rank Rendering Balance Restriction Damage Reload Outside SourceCallProgram
  SourceCall BlockWriteProgram EditedProgram EditedBlocks OwnerPath OwnerReplay
  UnifiedPairing.
Set Implicit Arguments.

Fixpoint ranges (bs:list OwnerValue) : list Patch :=
 match bs with
 | []=>[]
 | (a,z,v)::more=>(a,z-a,v)::ranges more
 end.
Lemma whole s : firstn (length (s:Text)) s=s.
Proof. induction s;cbn;congruence. Qed.

Theorem freeze_assembly old limit bs d r s : forall x y ds rs total,
 Nat.leb x (length old)=true ->
 freezeLoop limit (length old) x y d r s bs=Some (ds,rs,total) ->
 Assembly 0 (length old) old x (ranges bs) [] (after (interpretation old x bs)).
Proof.
 induction bs as [|[[a z] v] rest IH];intros x y ds rs total X H.
 - cbn [ranges interpretation after].
   replace (skipn x old) with (selected old x (length old-x)).
   + constructor. exact I.
   + unfold selected. rewrite <-(consumed _ _ X). apply whole.
 - cbn [freezeLoop] in H. destruct (andb _ _) eqn:Check;[|discriminate].
   apply andb_iff in Check as [O _]. unfold BlockWriteProgram.ordered in O.
   apply andb_iff in O as [O U]. apply andb_iff in O as [L N].
   destruct (freezeLoop _ _ _ _ _ _ _ _) as [[[changes keep] size]|] eqn:F;[|discriminate].
   assert (A:a<=z) by (apply le_bool in N;eapply trans;[apply le_S,le_n|exact N]).
   cbn [interpretation after ranges]. apply Write;[apply le_0_n|now apply le_bool| |].
   + rewrite split_order by now apply le_bool. now apply le_bool.
   + rewrite split_order by now apply le_bool. eapply IH;[exact U|exact F].
Qed.

Theorem commit_and_repair old limit bs ds rs total d r s result previous cfg :
 freezeLoop limit (length (units old)) 0 0 d r s bs=Some (ds,rs,total) ->
 spellFrozen (units old) (Some total) ds=Some (units result) ->
 merge 0 (length (units old)) 0 (units old) (ranges bs)=Some (units result,[]) /\
 (forall i, i<length (units old) -> Outside.outside (permitsBlock bs) i ->
    exists j, relocate (interpretation (units old) 0 bs) i=Some j /\ j<total /\
              get (units result) j=get (units old) i) /\
 freshlyPaired previous cfg old result.
Proof.
 intros H S.
 destruct (proj1 (frozen_result _ _ _ _ _ _ _ _ _ _ H) S) as [L E].
 pose proof (@freeze_assembly (units old) limit bs d r s 0 0 ds rs total eq_refl H) as A.
 pose proof (assembly_exact A) as K. rewrite ScopeBoundaries.append_nil in K.
 destruct (@local_write (units old) limit bs ds rs total d r s H) as [_ [_ [_ U]]].
 split;[now rewrite E|]. split;[now rewrite E|apply reparse_document].
Qed.

(* A mismatch is resolved from the live owner, independent of the value
   that failed re-import. No optional export participates in the decision. *)
Theorem fallback_repaired before after x y (recorded live:Text) :
 inlineKey x<>inlineKey y \/ role x<>role y ->
 let ok:=sameOwner (before++x::after) (before++y::after) in
 ok=false /\ OwnerPath.reconcile ok recorded live=live /\
 (forall other, OwnerPath.reconcile ok other live=live).
Proof.
 intros H. rewrite (@changed_payload before after x y H). repeat split.
Qed.
Print Assumptions commit_and_repair.
Print Assumptions fallback_repaired.
