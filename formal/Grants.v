(* A proposal cannot issue grants. The same cursor is reused through
   all replacements in their original order. In particular an insertion
   at a shared seam and a subsequent deletion can both be legal. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Operations Rendering Native StringEditor NativeEdit
  Selection Restriction Adjacent Rank Balance Bridge IndexedRows Pieces Reload Proposal GrantProgram.
Set Implicit Arguments.

Definition owns g a n := lo g <= a /\ a+n <= hi g.
Inductive allowed a n : list Grant -> Prop :=
| Here g gs : owns g a n -> allowed a n (g::gs)
| Later g gs : allowed a n gs -> allowed a n (g::gs).
Fixpoint ordered base gs :=
  match gs with
  | [] => True
  | g::tail => base<=lo g /\ lo g<=hi g /\ ordered (hi g) tail
  end.

Lemma granted g a n : permits (lo g) (hi g) a n=true <-> owns g a n.
Proof.
  split.
  - intro H. destruct (grant_inside _ _ _ _ H) as [L [R N]].
    split;[now apply le_bool|apply le_bool;now apply add_within].
  - intros [L R]. unfold permits.
    rewrite (proj1 (le_bool _ _) L), (proj1 (le_bool _ _) (trans (plus_left a n) R)).
    exact (suffix_fits _ _ _ (proj1 (le_bool _ _) R)).
Qed.
Lemma first_possible g a n :
  passed g a n=false <-> (a<hi g \/ (a=hi g /\ n=0)).
Proof.
  unfold passed. destruct (Nat.ltb _ _) eqn:T.
  - apply le_bool in T. split;[discriminate|].
    intros [H|[H _]];[exfalso; exact (no_cycle (trans T (le_S_n _ _ (le_S _ _ H))))|].
    subst. exfalso. exact (no_cycle T).
  - apply less_true in T. apply le_bool in T.
    destruct (Nat.eqb (hi g) a) eqn:E.
    + apply eqb_true in E. subst. destruct n.
      * split;[auto|reflexivity].
      * split;[discriminate|]. intros [D|[_ D]];[exfalso;exact (no_cycle D)|discriminate].
    + assert (X:a<hi g).
      { destruct (before_or_at a (hi g)) as [H|H];[assumption|].
        pose proof (both_way H T) as D. now rewrite D,self_equal in E. }
      split;[auto|]. intro. now destruct n.
Qed.
Lemma ordered_lower base gs a n :
  ordered base gs -> allowed a n gs -> base<=a.
Proof.
  intros O A. revert base O. induction A;intros base [L [V W]].
  - exact (trans L (proj1 H)).
  - exact (trans L (trans V (IHA _ W))).
Qed.
Theorem grant_complete gs : forall base a n, ordered base gs ->
  within gs a n=true <-> allowed a n gs.
Proof.
  induction gs as [|g gs IH];intros base a n O.
  - split; [discriminate|intro H;inversion H].
  - destruct O as [L [V D]]. unfold within. cbn [seekGrant].
    destruct (passed g a n) eqn:P.
    + split.
      * intro H. apply Later. now apply (proj1 (IH _ a n D)).
      * intro H. apply (proj2 (IH _ a n D)).
        inversion H as [g0 gs0 [Z K]|];subst;try assumption.
        assert (B:a<=hi g) by exact (trans (plus_left a n) K).
        assert (F:passed g a n=false).
        { apply first_possible. destruct n as [|k].
          - destruct (before_or_at a (hi g)) as [E|E];[now left|right;split;auto using both_way].
          - rewrite <-plus_n_Sm in K. left. exact (trans (le_n_S _ _ (plus_left _ _)) K). }
        congruence.
    + split;[intro H;apply Here;now apply granted|].
      intro H. apply granted. inversion H as [g0 gs0 Y|g0 gs0 Y];subst;try assumption.
      pose proof (@ordered_lower _ _ _ _ D Y) as A. apply first_possible in P.
      destruct P as [K |[K Z]];[exfalso;exact (no_cycle (trans K A))|].
      subst. unfold owns. rewrite <-plus_n_O. auto using le_n.
Qed.
Print Assumptions grant_complete.

Lemma discard_before g a n i k :
  passed g a n=true -> a+n<=i -> passed g i k=true.
Proof.
  unfold passed. intros P N.
  assert (X: S (hi g)<=i).
  { destruct (Nat.ltb (hi g) a) eqn:E.
    - apply le_bool in E. exact (trans E (trans (plus_left _ _) N)).
    - destruct n as [|n];[discriminate|].
      cbn [orb andb Nat.ltb Nat.leb] in P. apply eqb_true in P.
      rewrite P. rewrite <-plus_n_Sm in N. exact (trans (le_n_S _ _ (plus_left _ _)) N). }
  unfold Nat.ltb. rewrite (proj1 (le_bool _ _) X). reflexivity.
Qed.
Theorem persistent_frontier gs a n i k :
  a+n<=i -> seekGrant (seekGrant gs a n) i k=seekGrant gs i k.
Proof.
  intro N. induction gs as [|g gs IH];[reflexivity|].
  cbn [seekGrant]. destruct (passed g a n) eqn:H.
  - rewrite (@discard_before _ _ _ _ k H N). exact IH.
  - reflexivity.
Qed.
Lemma whole_grant a n :
  within [grant a (a+n)] a n=true.
Proof.
  assert (A:ordered a [grant a (a+n)]) by (cbn [ordered lo hi];auto using le_n,plus_left).
  apply (proj2 (@grant_complete _ a a n A)). apply Here. split;constructor.
Qed.
Lemma sub_sum n k : n+k-n=k.
Proof. apply sub_plus. Qed.
Lemma last_of (p tail:Text) : skipn (length (p++tail)-length tail) (p++tail)=tail.
Proof. rewrite length_app,cancel_end. apply drop_prefix. Qed.
Theorem single_positive (l old v r:Text) :
  let s:=l++old++r in
  seam s (length l)=true -> seam s (length l+length old)=true ->
  proposeOne s (l++v++r) (length l) (length l+length old)=Some (l++v++r).
Proof.
  cbn zeta. intro L. intro R. unfold proposeOne.
  rewrite !length_app, !assoc,not_beyond_start,sub_plus.
  assert (B: Nat.ltb (length l+length v+length r) (length l+length r)=false).
  { apply less_false,add_right,le_plus. }
  rewrite B,!keep_prefix,!cancel_end,<- !length_app.
  rewrite !app_assoc, !drop_prefix. destruct (sameText l l), (sameText r r);try contradiction.
  rewrite <- !app_assoc,!length_app,sub_plus,whole_grant,sub_plus,cancel_end,copy_exact.
  apply (native_all_edits (Change l old v (Tail r))). exact (conj L (conj R I)).
Qed.
Print Assumptions persistent_frontier.
Print Assumptions single_positive.

Lemma proposal_middle (v:Text) a b : Nat.leb (a+b) (length v)=true ->
  v=firstn a v++selected v a (length v-a-b)++skipn (length v-b) v.
Proof.
  intro H.
  assert (K: Nat.leb a (length v-b)=true).
  { apply suffix_fits. now rewrite comm. }
  assert (W:length v-a-b=length v-b-a).
  { pose proof (split_order _ _ H) as T.
    generalize (length v-(a+b)) T. intros z E. rewrite <-E.
    repeat rewrite <-assoc. rewrite !sub_plus. rewrite (comm a (b+z)), <-assoc, (comm z a), !sub_plus. reflexivity. }
  rewrite W. symmetry. apply middle_cut,le_bool,K.
Qed.
Theorem single_exact (l d r v result:Text) :
  proposeOne (l++d++r) v (length l) (length l+length d)=Some result ->
  exists value, v=l++value++r /\ result=v /\
    legal (l++d++r) 0 (Change l d value (Tail r)).
Proof.
  intro H. pose proof H as Y. unfold proposeOne in H.
  rewrite !length_app, !assoc,not_beyond_start,sub_plus in H.
  destruct (Nat.ltb (length v) (length l+length r)) eqn:F;[discriminate|].
  rewrite keep_prefix,cancel_end, <-(length_app l d),(app_assoc l d r),drop_prefix in H.
  destruct (sameText l _) as [L|];[|discriminate].
  destruct (sameText r _) as [R|];[|discriminate].
  set (value:=selected v (length l) (length v-length l-length r)).
  assert (E:v=l++value++r).
  { pose proof (proposal_middle v _ _ (less_true _ _ F)) as M. rewrite <-L,<-R in M. exact M. }
  assert (G:seam (l++d++r) (length l)=true /\ seam (l++d++r) (length l+length d)=true).
  { rewrite <-app_assoc,length_app,sub_plus,whole_grant in H.
    unfold nativeReplace in H. destruct (permits _ _ _ _),
     (seam _ (length l)),(seam _ (length l+length d));try discriminate;auto. }
  exists value. split;[exact E|]. split.
  - rewrite E in Y|-*. rewrite (single_positive _ _ _ _ (proj1 G) (proj2 G)) in Y.
    now injection Y.
  - exact (conj (proj1 G) (conj (proj2 G) I)).
Qed.
Print Assumptions single_exact.
