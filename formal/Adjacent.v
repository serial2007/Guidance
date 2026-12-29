(* Two changes live in different coordinate systems. The first writes
   [a,a+k) in the intermediate string, the second removes [b,b+m)
   there. Only intersecting or touching intervals have a single owner. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor Rank FenceLookup Balance
  Bridge Selection Restriction NativeEdit.
Set Implicit Arguments.
Definition touches a k b m := b<=a+k /\ a<=b+m.
Definition inside i a z := a<=i /\ i<z.
Lemma leftmost a b : lower a b<=a /\ lower a b<=b.
Proof. destruct (lower_both a b) as [A B]. split;apply le_bool;assumption. Qed.
Lemma rightmost a b : a<=upper a b /\ b<=upper a b.
Proof. destruct (upper_both a b) as [A B]. split;apply le_bool;assumption. Qed.
Lemma between i a b : inside i (lower a b) (upper a b) -> a<>b.
Proof.
  intro H. intro E. subst. unfold inside,lower,upper in H. rewrite leb_refl in H.
  destruct H as [A B]. exact (no_cycle (trans B A)).
Qed.
Lemma before_or_at a b : a<b \/ b<=a.
Proof.
  destruct (Nat.ltb a b) eqn:A;[left;now apply le_bool|right;apply le_bool;now apply Restriction.less_true].
Qed.
Theorem union_no_holes a k b m i :
  touches a k b m ->
  (inside i (lower a b) (upper (a+k) (b+m)) <->
   inside i a (a+k) \/ inside i b (b+m)).
Proof.
  intros [L R]. destruct (leftmost a b) as [P Q]. destruct (rightmost (a+k) (b+m)) as [U V].
  split.
  - intros [F T]. destruct (before_or_at i a) as [A|A].
    + right. split.
      * unfold lower in F. destruct (Nat.leb a b);[exfalso;exact (no_cycle (trans A F))|exact F].
      * exact (trans A R).
    + destruct (before_or_at i (a+k)) as [X|X];[now left|].
      right. split;[exact (trans L X)|].
      unfold upper in T. destruct (Nat.leb _ _); [exact T|exfalso; exact (no_cycle (trans T X))].
  - intros [[A B]|[A B]];split;[exact (trans P A)|exact (trans B U)|exact (trans Q A)|exact (trans B V)].
Qed.

Lemma position_from n h k a : a+k<=h ->
   h-k+n=a+n+(h-(a+k)).
Proof.
  intro E. pose proof (split_order _ _ (proj1 (le_bool _ _) E)) as B.
  set (s:=h-(a+k)) in *. replace h with (a+k+s) by assumption.
  now rewrite <-assoc,cancel_middle,<-assoc,(comm s n),assoc.
Qed.
Lemma before_cut i (pre from to_:Text) : i<=length pre ->
  firstn i (pre++from)=firstn i (pre++to_).
Proof.
  revert i. induction pre;intros [|i] L;[reflexivity|inversion L|reflexivity|].
  cbn [firstn app]. f_equal. apply IHpre. now apply le_S_n.
Qed.
Lemma after_cut p (pre suffix:Text) :
  skipn (length pre+p) (pre++suffix)=skipn p suffix.
Proof. induction pre; [reflexivity|exact IHpre]. Qed.
Lemma keeps_tail (pre x v tail:Text) h :
  length pre+length v<=h ->
  skipn (h-length v+length x) (pre++x++tail)=skipn h (pre++v++tail).
Proof.
  intro H. rewrite (@position_from (length x) h (length v) (length pre) H).
  rewrite !app_assoc. rewrite <-(length_app pre x).
  rewrite after_cut. pose proof (split_order _ _ (proj1 (le_bool _ _) H)) as P.
  set (d:=h-(length pre+length v)) in *.
  rewrite <-P. rewrite <-(length_app pre v). now rewrite after_cut.
Qed.

Lemma translated_range l h (pre removed inserted tail:Text) :
  l<=length pre -> length pre+length inserted<=h ->
  h<=length (pre++inserted++tail) ->
  l<=h-length inserted+length removed /\
  h-length inserted+length removed<=length (pre++removed++tail).
Proof.
  intros L R H. split.
  - rewrite (@position_from (length removed) _ _ _ R).
    exact (trans L (trans (plus_left _ _) (plus_left _ _))).
  - rewrite !length_app in H|-*. apply le_bool.
    pose proof (sub_le _ _ (length inserted) (proj1 (le_bool _ _) H)) as C.
    rewrite cancel_middle in C. rewrite (comm (length removed) (length tail)),assoc.
    apply add_right. exact C.
Qed.
Lemma max_under a b v : a<=v -> b<=v -> upper a b<=v.
Proof. unfold upper. destruct (Nat.leb a b);auto. Qed.
Theorem merged_bounds (p x k q u m v w:Text) :
  p++k++q = u++m++w ->
  let lo:=lower (length p) (length u) in
  let hi:=upper (length p+length k) (length u+length m) in
  let oldEnd:=hi-length k+length x in
  let newEnd:=hi-length m+length v in
  lo<=oldEnd /\ oldEnd<=length (p++x++q) /\
  lo<=newEnd /\ newEnd<=length (u++v++w) /\
  firstn lo (p++x++q)=firstn lo (u++v++w) /\
  skipn oldEnd (p++x++q)=skipn newEnd (u++v++w).
Proof.
  intro H. cbn zeta. destruct (leftmost (length p) (length u)) as [A B].
  destruct (rightmost (length p+length k) (length u+length m)) as [C D].
  assert (L:upper (length p+length k) (length u+length m)<=length (p++k++q)).
  { apply max_under;[|rewrite H];rewrite !length_app,assoc;apply plus_left. }
  destruct (@translated_range _ _ p x k q A C L) as [E F].
  rewrite H in L. destruct (@translated_range _ _ u v m w B D L) as [I J].
  split;[exact E|]. split;[exact F|]. split;[exact I|]. split;[exact J|]. split.
  - rewrite (@before_cut _ _ (x++q) (k++q) A),H,(@before_cut _ _ (m++w) (v++w) B). reflexivity.
  - rewrite (@keeps_tail p x k q _ C),(@keeps_tail u v m w _ D),H. reflexivity.
Qed.
Print Assumptions union_no_holes.
Print Assumptions merged_bounds.

Require Import MergeProgram Reload.
Lemma middle_cut (s:Text) l r : l<=r ->
  firstn l s ++ selected s l (r-l) ++ skipn r s=s.
Proof.
  intro K. rewrite app_assoc, <-concat_firstn,(split_order _ _ (proj1 (le_bool _ _) K)).
  apply take_drop.
Qed.
Lemma before_cap (l x rest:Text) limit :
  length (l++x++rest)<=limit -> Nat.leb (length l+length x) limit=true.
Proof.
  rewrite !length_app,assoc. intro L. apply le_bool. exact (trans (plus_left _ _) L).
Qed.
Theorem merge_live (p x k q u m v w:Text) limit :
  p++k++q = u++m++w ->
  length (p++x++q)<=limit -> length (p++k++q)<=limit -> length (u++v++w)<=limit ->
  touches (length p) (length k) (length u) (length m) ->
  exists l n a,
    signedRange limit (Some (length p)) (Some (length x)) (Some (length k))
                      (Some (length u)) (Some (length m)) (Some (length v)) =
       Some (l,n,a) /\
    l+n<=length (p++x++q) /\ l+a<=length (u++v++w) /\
    splice (p++x++q) l n (selected (u++v++w) l a)=u++v++w.
Proof.
  intros H O M N [L R].
  destruct (merged_bounds p x k q u m v w H) as [A [B [C [D [F T]]]]].
  unfold signedRange,extendRange,validRange.
  assert (Z:length (u++m++w)<=limit) by now rewrite <-H.
  rewrite (@before_cap _ _ _ _ O),(@before_cap _ _ _ _ M),
    (@before_cap _ _ _ _ Z),(@before_cap _ _ _ _ N),
    (proj1 (le_bool _ _) L), (proj1 (le_bool _ _) R),
    (proj1 (le_bool _ _) (trans B O)), (proj1 (le_bool _ _) (trans D N)).
  cbn [andb]. eexists. eexists. eexists. split; [reflexivity|].
  unfold splice. rewrite (split_order _ _ (proj1 (le_bool _ _) A)),
      (split_order _ _ (proj1 (le_bool _ _) C)),F,T.
  split;[exact B|]. split; [exact D|]. now apply middle_cut.
Qed.
Theorem disjoint_kept limit a old insert b take put :
  ~touches a insert b take -> extendRange limit a old insert b take put=None.
Proof.
  unfold extendRange. intro H. destruct (Nat.leb b (a+insert)) eqn:A,(Nat.leb a (b+take)) eqn:B;
    try (destruct (andb (validRange limit a old insert) (validRange limit b take put));reflexivity).
  exfalso. apply H. split;now apply le_bool.
Qed.
Print Assumptions merge_live.
Print Assumptions disjoint_kept.
