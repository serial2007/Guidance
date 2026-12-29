(* A reentrant documentChanged arrives in its own post-edit coordinates.
   Keep the two unchanged edges, not an end in a discarded coordinate
   system. This interval is solely a layout obligation, never an Edit. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender NativeEdit Rendering Operations StringEditor
               Selection Restriction Rank Balance Reload.
Set Implicit Arguments.
Require Import DeferredProgram.
Theorem received bound same known :
  capture bound same known=true <-> bound=true /\ (same=false \/ known=true).
Proof. destruct bound,same,known; cbn;intuition discriminate. Qed.
Definition outside (s t:Text) a :=
  front a+back a<=length s /\ front a+back a<=length t /\
  (forall n,n<=front a -> firstn n s=firstn n t) /\
  (forall n,n<=back a -> skipn (length s-n) s=skipn (length t-n) t).

Lemma leading n (l r:Text) : n<=length l -> firstn n (l++r)=firstn n l.
Proof.
  revert l. induction n as [|n IH];intros [|x xs] H;try reflexivity.
  - inversion H.
  - cbn [app firstn]. now rewrite IH by exact (le_S_n _ _ H).
Qed.
Lemma trailing n (l r:Text) : n<=length r ->
  skipn (length (l++r)-n) (l++r)=skipn (length r-n) r.
Proof.
  intro H. induction l as [|x xs IH];[reflexivity|].
  assert (L:n<=length (xs++r)).
  { rewrite length_app, comm. exact (trans H (plus_left _ _)). }
  assert (M:forall u, n<=u -> S u-n=S(u-n)).
  { intros u U. pose proof (split_order _ _ (proj1 (le_bool _ _) U)) as T.
    rewrite <-T,plus_n_Sm,!sub_plus. reflexivity. }
  cbn [length app]. rewrite M by assumption. exact IH.
Qed.
Lemma span_fits a b c : a+c <= a+(b+c).
Proof.
  apply plus_both;[constructor|]. rewrite comm. apply plus_left.
Qed.
Theorem one_notice (l x v r:Text) :
  let s:=l++x++r in let t:=l++v++r in
  outside s t (notice (length t) (length l) (length v)).
Proof.
  cbn zeta. unfold notice,noticeUnits.
  rewrite !length_app,!le_plus,sub_plus,le_plus,sub_plus.
  unfold outside. cbn [front back]. split;[rewrite !length_app;apply span_fits|].
  split;[rewrite !length_app;apply span_fits|]. split;intros k K.
  - now rewrite !leading by assumption.
  - rewrite !app_assoc. now rewrite !trailing by assumption.
Qed.

Lemma common a b : lowerEdge a b<=a /\ lowerEdge a b<=b.
Proof. destruct (lower_both a b). split;now apply le_bool. Qed.
Theorem joined s t u a b :
  outside s t a -> outside t u b -> outside s u (combine a b).
Proof.
  intros [A [_ [B C]]] [_ [D [E F]]].
  destruct (common (front a) (front b)) as [I J].
  destruct (common (back a) (back b)) as [K L].
  unfold outside,combine. cbn [front back].
  split;[exact (trans (plus_both I K) A)|].
  split;[exact (trans (plus_both J L) D)|].
  split;intros n H.
  - now rewrite (B _ (trans H I)),(E _ (trans H J)).
  - now rewrite (C _ (trans H K)),(F _ (trans H L)).
Qed.

(* Edits can be disjoint, overlap, split paragraphs and move all
   subsequent positions. The accumulator never consults their contents. *)
Inductive Notifications (s:Text) : Text -> Edges -> Prop :=
| First l x v r :
    s=l++x++r ->
    Notifications s (l++v++r) (notice (length (l++v++r)) (length l) (length v))
| More a l x v r :
    Notifications s (l++x++r) a ->
    Notifications s (l++v++r)
      (combine a (notice (length (l++v++r)) (length l) (length v))).
Theorem all_changes s t a : Notifications s t a -> outside s t a.
Proof.
  intro H. induction H;[subst;apply one_notice|].
  eapply joined;[eassumption|apply one_notice].
Qed.

Lemma untouched (s:Text) left right : left+right<=length s ->
  s=firstn left s ++ selected s left (length s-left-right) ++ skipn (length s-right) s.
Proof.
  intro H. pose proof (take_drop s left) as K.
  rewrite (concat_skipn s left (length s-left-right)) in K.
  assert (E:left+(length s-left-right)=length s-right).
  { rewrite <- (split_order _ _ (proj1 (le_bool _ _) H)).
    now rewrite <-assoc,sub_plus, (comm right _),cancel_end,assoc,cancel_end. }
  rewrite E in K. exact (eq_sym K).
Qed.
Theorem restored_window s t a : Notifications s t a ->
  let i:=front a in let j:=back a in
  i+j<=length t /\
  s=firstn i s++selected s i (length s-i-j)++skipn (length s-j) s /\
  t=firstn i s++selected t i (affected (length t) a)++skipn (length s-j) s.
Proof.
  intro H. cbn zeta. destruct (all_changes H) as [L [R [P Q]]].
  split;[assumption|]. split;[now apply untouched|].
  rewrite (P _ (le_n _)),(Q _ (le_n _)). now apply untouched.
Qed.
Print Assumptions all_changes.
Print Assumptions restored_window.

(* Reported extents may include the synthetic terminal paragraph unit.
   Even an unbounded nonnegative notification cannot wrap either subtraction. *)
Lemma clips units given : noticeUnits units given <= units.
Proof.
  unfold noticeUnits. destruct (Nat.leb _ _) eqn:L;[now apply le_bool|constructor].
Qed.
Lemma notice_bounds units pos added :
  let a:=notice units pos added in
  front a+back a<=units /\ front a+affected units a+back a=units.
Proof.
  cbn zeta. unfold notice,affected. cbn [front back].
  set (p:=noticeUnits units pos). set (k:=noticeUnits (units-p) added).
  assert (A:p+(units-p)=units) by (apply split_order,le_bool,clips).
  assert (B:k+(units-p-k)=units-p) by (apply split_order,le_bool,clips).
  assert (C:units-p-(units-p-k)=k).
  { pose proof (cancel_end k (units-p-k)) as H. now rewrite B in H. }
  rewrite C,<-assoc,B,A. split;[|reflexivity].
  assert (D:(units-p-k)<=units-p).
  { pose proof (plus_left (units-p-k) k) as D. now rewrite comm, B in D. }
  pose proof (plus_both (le_n p) D) as T. now rewrite A in T.
Qed.
Theorem terminal (left old fresh:Text) extra :
  let t:=left++fresh in
  outside (left++old) t (notice (length t) (length left) (length fresh+extra)).
Proof.
  cbn zeta. unfold outside,notice,noticeUnits.
  rewrite length_app,le_plus,sub_plus.
  assert (E:(if Nat.leb (length fresh+extra) (length fresh)
             then length fresh+extra else length fresh)=length fresh).
  { destruct (Nat.leb _ _) eqn:L;[|reflexivity].
    apply le_bool in L. exact (both_way L (plus_left _ _)). }
  rewrite E. cbn [front back].
  pose proof (sub_plus (length fresh) 0) as W. rewrite <- plus_n_O in W. rewrite W,<-plus_n_O.
  split;[rewrite length_app;apply plus_left|]. split;[apply plus_left|].
  split;intros n N.
  - now rewrite !leading by assumption.
  - inversion N. subst. rewrite <-length_app. rewrite !trailing by apply le_0_n.
    assert (Z:forall a:Text,skipn (length a-0) a=[]).
    { intro x. assert (M:forall n, n-0=n) by (intros [];reflexivity). rewrite M. induction x;auto. }
    now rewrite !Z.
Qed.
Print Assumptions notice_bounds.
Print Assumptions terminal.
