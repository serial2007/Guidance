(* The production edit builder trims equal edges before splicing a
   persistent leaf, a table cell or an explicitly replaced document.
   Text is arbitrary, including malformed surrogate sequences. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Rendering StringEditor Native NativeEdit
               Selection Restriction Rank Balance Bridge Reload MiddleProgram.
Set Implicit Arguments.

Lemma start_ok s : seam s 0=true.
Proof. reflexivity. Qed.
Lemma end_ok s : seam s (length s)=true.
Proof. unfold seam. rewrite never_self,self_equal. now destruct (Nat.eqb _ _). Qed.
Opaque seam.
Lemma at_unit n (s:Text) : S n<=length s ->
  skipn n s=get s n::skipn (S n) s.
Proof.
  revert s. induction n as [|n IH];intros [|x xs] H;try solve [inversion H].
  all: try reflexivity. exact (IH xs (le_S_n _ _ H)).
Qed.
Lemma one_more s a : S a<=length s ->
  firstn (S a) s=firstn a s++[get s a].
Proof.
  intro L. pose proof (concat_firstn s a 1) as H.
  rewrite <-plus_n_Sm,<-plus_n_O in H. rewrite H. unfold selected.
  now rewrite (@at_unit a s L).
Qed.
Definition leading s t a :=
  a<=length (s:Text) /\ a<=length (t:Text) /\ firstn a s=firstn a t.
Lemma prefix_enabled s t a : forward s t a=true ->
  S a<=length s /\ S a<=length t /\ get s a=get t a.
Proof.
  cbv zeta delta [forward] beta. destruct (Nat.ltb a (length s)) eqn:A,(Nat.ltb a (length t)) eqn:B;try discriminate.
  cbn [andb]. intro H. apply eqb_true in H. apply le_bool in A,B. auto.
Qed.
Theorem prefix_scan s t fuel : forall a, leading s t a -> length s<=a+fuel ->
  let n:=scan (forward s t) S fuel a in leading s t n /\ forward s t n=false.
Proof.
  induction fuel as [|fuel IH]; intros a [L [R E]] F.
  - cbn [scan]. rewrite <-plus_n_O in F. split;[now split|].
    unfold forward. rewrite (less_false _ _ (proj1 (le_bool _ _) F)). reflexivity.
  - cbn [scan]. destruct (forward s t a) eqn:H.
    + destruct (prefix_enabled s t a H) as [X [Y Z]].
      apply IH;[|now rewrite <-plus_n_Sm in F].
      unfold leading. rewrite (@one_more _ _ X),(@one_more _ _ Y),E,Z. auto.
    + unfold leading. auto.
Qed.

Lemma shorter (s:Text) : forall n, firstn n (firstn (S n) s)=firstn n s.
Proof.
  induction s as [|x xs IH]; intros [|n]; try reflexivity.
  cbn [firstn]. now rewrite IH.
Qed.
Lemma leading_prev s t n : leading s t (S n) -> leading s t n.
Proof.
  intros [A [B E]]. split;[exact (trans (le_S n n (le_n n)) A)|].
  split;[exact (trans (le_S n n (le_n n)) B)|].
  now rewrite <-(shorter s n), E, shorter.
Qed.
Theorem back_from_cut s t fuel : forall a, leading s t a -> a<=fuel ->
  let n:=scan (retreat s t) Nat.pred fuel a in
  leading s t n /\ seam s n=true /\ seam t n=true.
Proof.
  induction fuel as [|fuel IH];intros a H L;cbn [scan].
  - inversion L. subst. rewrite !start_ok. auto.
  - destruct (retreat s t a) eqn:T.
    + destruct a as [|a].
      * unfold retreat in T. rewrite !start_ok in T. discriminate.
      * apply IH;[now apply leading_prev|exact (le_S_n _ _ L)].
    + unfold retreat in T. destruct (seam s a),(seam t a);try discriminate;auto.
Qed.
Lemma prefix_ready s t :
  let a:=alignedStart s t in leading s t a /\ seam s a=true /\ seam t a=true.
Proof.
  unfold alignedStart. apply back_from_cut;[|constructor].
  assert (A:leading s t 0) by (unfold leading;auto using le_0_n).
  exact (proj1 (@prefix_scan s t (length s) 0 A (le_n _))).
Qed.

(* The trailing cursors move in lockstep. Their distances to the
   respective ends are equal; an advance can never pass just one end. *)
Definition suffix s t a b z :=
  a<=b /\ a<=z /\ skipn b (s:Text)=skipn z (t:Text) /\
  exists n,length s=b+n /\ length t=z+n.
Lemma decrement s t a b z :
  suffix s t a b z -> backward s t a b z=true ->
  suffix s t a (Nat.pred b) (Nat.pred z).
Proof.
  intros [_ [_ [E [n [B Z]]]]] H. unfold backward in H.
  destruct (Nat.ltb a b) eqn:L,(Nat.ltb a z) eqn:R; try discriminate.
  cbn [andb] in H. apply eqb_true in H. apply le_bool in L,R.
  destruct b as [|b];[inversion L|]. destruct z as [|z];[inversion R|].
  cbn [Nat.pred]. split;[now apply le_S_n|]. split;[now apply le_S_n|].
  split.
  - assert (X:S b<=length s) by (rewrite B;apply plus_left).
    assert (Y:S z<=length t) by (rewrite Z;apply plus_left).
    assert (D:forall k,S k-1=k) by (intros [];reflexivity).
    rewrite !D in H. now rewrite (@at_unit b s X),(@at_unit z t Y),H,E.
  - exists (S n). now rewrite <- !plus_n_Sm.
Qed.

Theorem suffix_scan s t a fuel : forall b z, suffix s t a b z -> b<=fuel ->
  let '(i,j):=paired (backward s t a) Nat.pred fuel b z in
  suffix s t a i j /\ backward s t a i j=false.
Proof.
  induction fuel as [|fuel IH];intros b z H L;cbn [paired].
  - inversion L. subst. split;[assumption|]. unfold backward.
    reflexivity.
  - destruct (backward s t a b z) eqn:G;[|auto].
    apply IH;[eapply decrement;eassumption|].
    destruct b;[apply le_0_n|exact (le_S_n _ _ L)].
Qed.
Lemma suffix_zero s t a b z : suffix s t a b z -> length s<=b ->
  seam s b=true /\ seam t z=true.
Proof.
  intros [_ [_ [_ [n [X Y]]]]] L. rewrite X in L.
  destruct n as [|n].
  - rewrite <-plus_n_O in X,Y. now rewrite <-X,<-Y,!end_ok.
  - rewrite <-plus_n_Sm in L. exfalso. exact (no_cycle (trans (le_n_S _ _ (plus_left b n)) L)).
Qed.
Lemma suffix_next s t a b z :
  suffix s t a b z -> extend s t b z=true ->
  S b<=length s /\ S z<=length t /\ suffix s t a (S b) (S z).
Proof.
  intros [A [C [E [n [X Y]]]]] G.
  destruct n as [|n].
  - rewrite <-plus_n_O in X,Y. unfold extend in G.
    rewrite <-X,<-Y,!end_ok in G. discriminate.
  - rewrite <-plus_n_Sm in X,Y.
    assert (L:S b<=length s) by (rewrite X;now apply le_n_S,plus_left).
    assert (R:S z<=length t) by (rewrite Y;now apply le_n_S,plus_left).
    rewrite (@at_unit b s L),(@at_unit z t R) in E. injection E as _ T.
    split;[assumption|]. split;[assumption|]. unfold suffix.
    split;[now apply le_S|]. split;[now apply le_S|]. split;[assumption|].
    exists n. now split.
Qed.
Theorem suffix_align s t a fuel : forall b z, suffix s t a b z -> length s<=b+fuel ->
  let '(i,j):=paired (extend s t) S fuel b z in
  suffix s t a i j /\ seam s i=true /\ seam t j=true.
Proof.
  induction fuel as [|fuel IH];intros b z H L;cbn [paired].
  - rewrite <-plus_n_O in L. exact (conj H (suffix_zero H L)).
  - destruct (extend s t b z) eqn:T.
    + destruct (suffix_next H T) as [_ [_ K]].
      apply IH;[assumption|now rewrite <-plus_n_Sm in L].
    + unfold extend in T. destruct (seam s b), (seam t z);try discriminate;auto.
Qed.

Theorem ends_ready s t a :
  leading s t a ->
  let '(b,z):=alignedEnds s t a in
  suffix s t a b z /\ seam s b=true /\ seam t z=true.
Proof.
  intros [A [B _]]. unfold alignedEnds.
  assert (H: suffix s t a (length s) (length t)).
  { split;[assumption|]. split;[assumption|].
    assert (Z:forall v:Text,skipn (length v) v=[]).
    { intro v. induction v;auto. }
    rewrite !Z. split;[reflexivity|]. exists 0. now rewrite <- !plus_n_O. }
  pose proof (@suffix_scan s t a (length s) (length s) (length t) H (le_n _)) as T.
  destruct (paired _ _ _ _ _) as [b z]. destruct T as [T _].
  apply suffix_align;[exact T|].
  destruct T as [_ [_ [_ [n [C _]]]]].
  rewrite C,sub_plus. constructor.
Qed.

Definition legalCut (s:Text) a b :=
  a<=b /\ b<=length s /\ seam s a=true /\ seam s b=true.
Definition write (s t:Text) a count added :=
  nativeCommit s (nativeReplace s (Some (0,[])) (Some a) (Some count) (selected t a added)).
Lemma positive_write s t a b z :
  legalCut s a b -> legalCut t a z ->
  firstn a s=firstn a t -> skipn b s=skipn z t ->
  write s t a (b-a) (z-a)=Some t.
Proof.
  intros [A [B [L R]]] [C _] P Q.
  pose proof (split_order a b (proj1 (le_bool _ _) A)) as X.
  pose proof (split_order a z (proj1 (le_bool _ _) C)) as Y.
  assert (V:permits 0 (length s) a (b-a)=true).
  { unfold permits. rewrite (proj1 (le_bool _ _) (trans A B)).
    exact (sub_le _ _ a (proj1 (le_bool _ _) B)). }
  unfold write,nativeReplace. rewrite V,L,X,R. cbn [negb nativeCommit skipn app].
  assert (Z:a-0=a) by (destruct a;reflexivity). rewrite Z,P,Q,<-app_assoc.
  pose proof (concat_skipn t a (z-a)) as T. rewrite Y in T.
  now rewrite <-T,take_drop.
Qed.
Theorem both_directions s t :
  let '(a,n,x,k):=middle s t in
  a=x /\ legalCut s a (a+n) /\ legalCut t x (x+k) /\
  firstn a s=firstn x t /\ skipn (a+n) s=skipn (x+k) t /\
  write s t a n k=Some t /\ write t s x k n=Some s.
Proof.
  unfold middle. destruct (prefix_ready s t) as [H [X Y]].
  set (a:=alignedStart s t) in *.
  pose proof (@ends_ready s t a H) as K.
  destruct (alignedEnds _ _ _) as [b z].
  destruct H as [_ [_ P]]. destruct K as [[A [B [Q [d [R T]]]]] [M N]].
  assert (L:legalCut s a b).
  { unfold legalCut. split;[exact A|]. split;[rewrite R; apply plus_left|auto]. }
  assert (U:legalCut t a z).
  { unfold legalCut. split;[exact B|]. split;[rewrite T; apply plus_left|auto]. }
  rewrite (split_order a b (proj1 (le_bool _ _) A)),(split_order a z (proj1 (le_bool _ _) B)).
  split;[reflexivity|]. split;[exact L|]. split;[exact U|].
  split;[exact P|]. split;[exact Q|]. split.
  - exact (positive_write L U P Q).
  - exact (positive_write U L (eq_sym P) (eq_sym Q)).
Qed.
Print Assumptions prefix_scan.
Print Assumptions suffix_scan.
Print Assumptions suffix_next.
Print Assumptions both_directions.

(* Feed the computed middle to the storage interpreter. No implicit
   decomposition or precomputed matching edges are supplied by its caller. *)
Require Import Gap SourceRows.
Definition spell (s t:Text) :=
  let '(a,n,x,k):=middle s t in
  (firstn a s,selected s a n,selected t x k,skipn (a+n) s).
Theorem splits s t :
  let '(lhs,old,new,rhs):=spell s t in
  s=lhs++old++rhs /\ t=lhs++new++rhs /\
  middle s t=(length lhs,length old,length lhs,length new).
Proof.
  pose proof (both_directions s t) as H. unfold spell.
  destruct (middle s t) as [[[a n] x] k] eqn:M.
  destruct H as [E [[_ [X _]] [[_ [Y _]] [L [R _]]]]]. subst x.
  split;[apply decompose_at|]. split;[rewrite L,R;apply decompose_at|].
  assert (K:forall (v:Text) n, a+n<=length v -> length (selected v a n)=n).
  { intros v m B. pose proof (proj1 (le_bool _ _) (trans (plus_left _ _) B)) as A.
    unfold selected. apply keep_length. rewrite (consumed _ _ A).
    exact (suffix_fits _ _ _ (proj1 (le_bool _ _) B)). }
  now rewrite (K s n X),(K t k Y),(keep_length s a (proj1 (le_bool _ _) (trans (plus_left _ _) X))).
Qed.
Fixpoint storage p :=
  match p with
  | Tail tail=>End tail
  | Change keep s t more=>
    let '(lhs,old,new,rhs):=spell s t in Gap keep lhs old new rhs (storage more)
  end.
Lemma original_plan p : full (storage p)=p.
Proof.
  induction p as [tail|keep s t more IH];[reflexivity|].
  pose proof (splits s t) as H. cbn [storage].
  destruct (spell s t) as [[[l x] y] r]. destruct H as [A [B _]].
  cbn [full]. now rewrite <-A,<-B,IH.
Qed.
Theorem one_source_for_both p :
  legal (before p) 0 p ->
  submitAll (before p) 0 p (Some (0,[])) =
    Some (execute (narrow [] (storage p)) (before p)) /\
  execute (narrow [] (storage p)) (before p)=after p.
Proof.
  intro L. pose proof (native_gap_and_spelling (storage p)) as H.
  rewrite original_plan in H. specialize (H L). split;[exact H|].
  rewrite (native_all_edits p L) in H. now injection H.
Qed.
Theorem every_string (s t:string) :
  let '(a,n,x,k):=middle (units s) (units t) in
  option_map asString (write (units s) (units t) a n k)=Some t /\
  option_map asString (write (units t) (units s) x k n)=Some s.
Proof.
  pose proof (both_directions (units s) (units t)) as H.
  destruct (middle _ _) as [[[a n] x] k].
  destruct H as [_ [_ [_ [_ [_ [F B]]]]]].
  rewrite F,B. cbn [option_map]. now rewrite !exact_string.
Qed.
Print Assumptions splits.
Print Assumptions one_source_for_both.
Print Assumptions every_string.

(* The generated code uses QStringView::size_type to find the edges.
   The piece store uses int and reports offsets in two different strings.
   Prove both additions fit the consumer's limit before narrowing. *)
Require Import RankSplice.
Theorem receipt_fits original total initial base s t limit :
  original<=limit -> initial+length s<=original ->
  spliceable total base (length s) (length t) limit=true ->
  let '(a,n,x,k):=middle s t in
  initial+a+n<=limit /\ base+x+k<=limit /\ base+x+n<=total.
Proof.
  intros O I W. apply capacity in W. destruct W as [_ [L [R T]]].
  assert (X:base+length s<=total).
  { apply le_bool,add_within;now apply le_bool. }
  assert (Y:base<=total-length s).
  { apply le_bool. rewrite comm in X. apply suffix_fits. now apply le_bool. }
  pose proof (both_directions s t) as H.
  destruct (middle s t) as [[[a n] x] k].
  destruct H as [E [[_ [S0 _]] [[_ [T0 _]] _]]]. subst x.
  rewrite <- !assoc. split.
  - exact (trans (plus_both (le_n initial) S0) (trans I O)).
  - split.
    + exact (trans (plus_both Y T0) T).
    + exact (trans (plus_both (le_n base) S0) X).
Qed.
Print Assumptions receipt_fits.
