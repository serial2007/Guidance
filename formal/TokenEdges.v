(* Cursor columns identify visible units. The source anchors for escapes
   and entities are internal to their spelling, not necessarily a boundary.
   A kept token occupies [first,past), even when it has multiple glyphs. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Operations StringEditor NativeEdit Rank Balance Bridge.
Set Implicit Arguments.
Record Span := span { first:nat; anchor:nat; past:nat }.
Definition within s := first s<=anchor s /\ anchor s<past s.
Definition before s := first s.
Definition after s := past s.
Theorem narrower l r : within l -> within r -> after l<=before r ->
  S (anchor l)<=after l /\ before r<=anchor r /\
  forall p n, permits (after l) (before r) p n=true ->
    permits (S (anchor l)) (anchor r) p n=true.
Proof.
  intros [A B] [C D] _.
  split;[exact B|split;[exact C|]]. intros p n H. unfold permits in *.
  apply Damage.andb_iff in H as [H N]. apply Damage.andb_iff in H as [L U].
  apply Damage.andb_iff. split.
  - apply Damage.andb_iff. split;apply le_bool.
    + exact (trans B (proj2 (le_bool _ _) L)).
    + exact (trans (proj2 (le_bool _ _) U) C).
  - apply le_bool. apply le_bool in N. eapply trans;[exact N|].
    apply le_bool,sub_le,le_bool. exact C.
Qed.
(* Two nonoverlapping protected spellings, a replacement and an
   arbitrary suffix. Neither protecting delimiter is copied partially. *)
Theorem intact (pre left deleted right post v:Text) :
  let s:=(pre++left)++deleted++(right++post) in
  let at_:=length pre+length left in
  splice s at_ (length deleted) v = pre++left++v++right++post.
Proof.
  cbn zeta. rewrite <-length_app,write_exact. now rewrite <-app_assoc.
Qed.
Print Assumptions narrower.
Print Assumptions intact.

(* Ordinary glyphs, escapes and decoded entities use the very same
   contract. The entity terminator follows at least one eligible unit.
   The empty/missing sentinel is never an owner. *)
Lemma ordinary i : within (span i i (S i)).
Proof. split;constructor. Qed.
Lemma escaped i : within (span i (S i) (S (S i))).
Proof. split;[apply le_S|];constructor. Qed.
Lemma entity i n : within (span i i (S (i+n))).
Proof. split;[constructor|apply le_n_S,plus_left]. Qed.

(* Owner boundaries are independent of arbitrary literal text surrounding
   an insertion. An edit of the same length as the entire original token
   is still unauthorized when it starts inside a kept spelling. *)
Theorem safe_cuts l r start count :
  within l -> within r -> permits (after l) (before r) start count=true ->
  past l<=start /\ start+count<=first r /\
  (forall p, (first l<=p /\ p<past l) \/ (first r<=p /\ p<past r) ->
              p<start \/ start+count<=p).
Proof.
  intros _ _ H. unfold permits,after,before in H.
  apply Damage.andb_iff in H as [H N]. apply Damage.andb_iff in H as [L U].
  apply le_bool in L.
  assert (Q:start+count<=first r) by (apply le_bool;exact (@Selection.add_within _ _ _ U N)).
  split;[assumption|split;[assumption|]]. intros p [[_ X]|[X _]].
  - left. exact (trans X L).
  - right. exact (trans Q X).
Qed.
Print Assumptions safe_cuts.
