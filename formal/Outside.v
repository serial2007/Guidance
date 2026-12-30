(* Pointwise non-interference for the checked multi-range writer.
   A retention witness ties each surviving unit to its old occurrence,
   not to a search for another occurrence with equal spelling. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Native Operations Rendering StringEditor Rank Balance
  Bridge NativeEdit Pieces Reload Proposal Selection Restriction Adjacent.
Set Implicit Arguments.

(* Only a grant containing a unit could authorize its removal. Zero-size
   insertions shift positions but have no authority over any original unit. *)
Definition outside (allow:nat->nat->bool) pos :=
  forall a n, allow a n=true -> a<=pos -> pos<a+n -> False.

Fixpoint relocate p i : option nat :=
  match p with
  | Tail t=>if Nat.ltb i (length t) then Some i else None
  | Change keep removed value rest=>
      if Nat.ltb i (length keep) then Some i else
      if Nat.ltb i (length keep+length removed) then None else
      match relocate rest (i-(length keep+length removed)) with
      | Some j=>Some (length keep+length value+j)
      | None=>None
      end
  end.

Lemma at_prefix l r i : i<length l -> get (l++r) i=get l i.
Proof.
  revert i. induction l as [|x l IH];intros [|i] H;
    try reflexivity; try solve [inversion H].
  apply IH. exact (le_S_n _ _ H).
Qed.
Lemma at_tail l r j : get (l++r) (length l+j)=get r j.
Proof.
  unfold get. revert j. induction l; intro;[reflexivity|]. now cbn.
Qed.
Lemma plus_mono a b c : b<c -> a+b<a+c.
Proof. intro H. unfold lt. rewrite plus_n_Sm. now apply plus_both. Qed.
Lemma plus_cancel a b c : a+b<a+c -> b<c.
Proof. induction a;[auto|]. intro H. apply IHa. now apply le_S_n. Qed.

Theorem pointwise p allow : forall base i,
  scoped allow base p -> i<length (before p) -> outside allow (base+i) ->
  exists j, relocate p i=Some j /\ j<length (after p) /\
            get (after p) j=get (before p) i.
Proof.
  induction p as [tail|keep removed value rest IH]; intros base i G V O.
  - exists i. cbn [relocate before after] in *. split;[|auto].
    unfold Nat.ltb. now rewrite (proj1 (le_bool _ _) V).
  - cbn [before after relocate scoped] in *. destruct G as [A B].
    destruct (Nat.ltb i (length keep)) eqn:P.
    + apply le_bool in P. exists i. split;[reflexivity|]. split.
      * rewrite length_app. exact (trans P (plus_left _ _)).
      * now rewrite !at_prefix by assumption.
    + apply less_true,le_bool in P.
      destruct (Nat.ltb i (length keep+length removed)) eqn:Q.
      * exfalso. apply le_bool in Q. apply (O _ _ A).
        -- now apply plus_both.
        -- rewrite <-assoc. now apply plus_mono.
      * apply less_true in Q.
        pose proof (split_order _ _ Q) as D.
        set (k:=i-(length keep+length removed)) in *.
        assert (L:k<length (before rest)).
        { apply plus_cancel with (a:=length keep+length removed).
          rewrite D. rewrite !length_app,assoc in V. exact V. }
        destruct (IH _ _ B L) as [j [J [W T]]].
        { rewrite <- !assoc. rewrite assoc with (a:=length keep). now rewrite D. }
        rewrite J. eexists. split;[reflexivity|]. split.
        -- rewrite !length_app,assoc. now apply plus_mono.
        -- rewrite (app_assoc keep value),(app_assoc keep removed),<-D.
           rewrite <- !length_app, !at_tail. exact T.
Qed.

Theorem every_checked_write old proposed grants deltas out :
  stageRanges old proposed grants deltas 0 0 []=Some out ->
  exists witness, before witness=old /\ after witness=out /\
   (forall pos, pos<length old -> outside grants pos ->
     exists dest, relocate witness pos=Some dest /\ dest<length out /\
                   get out dest=get old pos).
Proof.
  intro H. destruct (@one_authority _ _ _ _ _ H) as [E [p [B [A [_ S]]]]].
  exists p. subst. split;[reflexivity|]. split;[reflexivity|].
  intros pos I O. exact (@pointwise p grants 0 pos S I O).
Qed.
Print Assumptions every_checked_write.
(* Different occurrences cannot collapse into a single survivor. The
   relocation is strictly increasing on its entire surviving domain. *)
Theorem ordered_positions p : forall a b x y,
  a<b -> relocate p a=Some x -> relocate p b=Some y -> x<y.
Proof.
  induction p as [t|k d v rest IH]; intros a b x y L A B;cbn [relocate] in A,B.
  - destruct (Nat.ltb a _),(Nat.ltb b _);inversion A;inversion B;subst;assumption.
  - destruct (Nat.ltb a (length k)) eqn:U, (Nat.ltb b (length k)) eqn:V.
    + inversion A;inversion B;subst;assumption.
    + inversion A;subst. destruct (Nat.ltb b (length k+length d));[discriminate|].
      destruct (relocate rest (b-(length k+length d))) as [j|];[|discriminate]. injection B as B;subst.
      apply le_bool in U. exact (trans U (trans (plus_left _ _) (plus_left _ _))).
    + apply le_bool in V. apply less_true,le_bool in U.
      exfalso. exact (no_cycle (trans L (trans (le_S_n _ _ (le_S _ _ V)) U))).
    + destruct (Nat.ltb a (length k+length d)) eqn:M,
        (Nat.ltb b (length k+length d)) eqn:N;try discriminate.
      destruct (relocate rest (a-_)) eqn:F, (relocate rest (b-_)) eqn:G;try discriminate.
      injection A as A;injection B as B;subst.
      apply plus_mono. eapply IH;[|exact F|exact G].
      apply plus_cancel with (a:=length k+length d).
      apply less_true in M,N. now rewrite (split_order _ _ M),(split_order _ _ N).
Qed.

(* A chain records actual calls, not only conforming plans. The next
   protected position is the image from the preceding call. *)
Inductive Untouched : Text -> nat -> Text -> nat -> Prop :=
| Same s i : Untouched s i s i
| More s i proposed grants ds t p j r k :
  stageRanges s proposed grants ds 0 0 []=Some t ->
  before p=s -> after p=t -> scoped grants 0 p ->
  outside grants i -> relocate p i=Some j ->
  Untouched t j r k -> Untouched s i r k.
Theorem during_session s i t j :
  Untouched s i t j -> i<length s -> j<length t /\ get t j=get s i.
Proof.
  intro H. induction H as [s i|s i v g ds t p j r k W B A S O M C IH].
  - auto.
  - subst s t. intro L.
    destruct (@pointwise p g 0 i S L O) as [x [X [K E]]].
    rewrite M in X. injection X as X. subst x.
    destruct (IH K) as [Z D]. now rewrite D,E.
Qed.
Print Assumptions ordered_positions.
Print Assumptions during_session.
Require Import KeptRuns Origins GrantProgram.

(* Close the gap between retained occurrences, the grant reader and
   range assembly. The grant predicate is no longer a free parameter. *)
Theorem from_retained old proposed runs grants deltas out :
  gaps (length old) (length proposed) 0 0 runs=Some grants ->
  stageRanges old proposed (within grants) deltas 0 0 []=Some out ->
  exists witness, before witness=old /\ after witness=out /\
    (forall i, i<length old -> protected i runs ->
      exists j, relocate witness i=Some j /\ j<length out /\ get out j=get old i) /\
    (forall i j x y, i<j -> relocate witness i=Some x -> relocate witness j=Some y -> x<y).
Proof.
  intros G W.
  destruct (@every_checked_write _ _ _ _ _ W) as [p [L [R H]]].
  exists p. split;[assumption|]. split;[assumption|]. split.
  - intros i B P. apply H;[assumption|].
    intros a n A F Z. destruct (@retained_safe _ _ _ _ _ _ _ G P A) as [U|V].
    + exact (no_cycle (trans U F)).
    + exact (no_cycle (trans Z V)).
  - apply ordered_positions.
Qed.
Print Assumptions from_retained.
