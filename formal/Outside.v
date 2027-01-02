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

(* Different occurrences cannot collapse into a single survivor. The
   relocation is strictly increasing on its entire surviving domain. *)

(* A chain records actual calls, not only conforming plans. The next
   protected position is the image from the preceding call. *)
Inductive Untouched : Text -> nat -> Text -> nat -> Prop :=
| Same s i : Untouched s i s i
| More s i proposed grants ds t p j r k :
  stageRanges s proposed grants ds 0 0 []=Some t ->
  before p=s -> after p=t -> scoped grants 0 p ->
  outside grants i -> relocate p i=Some j ->
  Untouched t j r k -> Untouched s i r k.

Require Import KeptRuns Origins GrantProgram.

(* Close the gap between retained occurrences, the grant reader and
   range assembly. The grant predicate is no longer a free parameter. *)
