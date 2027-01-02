(* All visible locations can be wrong, including a stream where several
   unbound inputs cross the next hidden task marker or table annotation.
   A complete owner narrows the cap for all earlier estimates. The cap
   for the hidden annotation proof is tracked independently. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native Operations Rendering StringEditor NativeEdit
 Rank Selection Balance Restriction Damage Pieces Reload Lifetime WriteState
 MiddleProgram GapProgram GapBinding GapProgress.
Require Middle RefHistory Bridge PageSplice FenceLookup.

Lemma left_max a b : a<=Nat.max a b.
Proof. revert b. induction a;intros [|b];try apply le_0_n;[apply le_n|apply le_n_S,IHa]. Qed.

(* These results supply a stopping condition for each unbounded while
   in C++ as well as the bounds of every intermediate index. *)
Lemma advance_until s high fuel : forall x,
 seam s high=true -> x<=high -> high<=x+fuel ->
 let i:=scan (fun j=>negb (seam s j)) S fuel x in
 x<=i /\ i<=high /\ seam s i=true.
Proof.
 induction fuel as [|n IH];intros x H L F.
 - rewrite <-plus_n_O in F. rewrite (both_way L F). auto using le_n.
 - cbn [scan]. destruct (seam s x) eqn:E;[cbn [negb];auto using le_n|].
   assert (T:x<high).
   { destruct (Nat.leb high x) eqn:B.
     - apply le_bool in B. rewrite (both_way L B) in E. congruence.
     - now apply PageSplice.opposite. }
   rewrite <-plus_n_Sm in F. destruct (IH (S x) H T F) as [A R].
   split;[exact (trans (le_S _ _ (le_n _)) A)|exact R].
Qed.
Lemma retreat_until s low fuel : forall x,
 seam s low=true -> low<=x -> x<=fuel ->
 let i:=scan (fun j=>negb (seam s j)) Nat.pred fuel x in
 low<=i /\ i<=x /\ seam s i=true.
Proof.
 induction fuel as [|n IH];intros x H L F.
 - inversion F;subst. inversion L;subst. auto using le_n.
 - cbn [scan]. destruct (seam s x) eqn:E;[cbn [negb];auto using le_n|].
   destruct x as [|x];[rewrite Middle.start_ok in E;discriminate|].
   assert (T:low<=x) by (inversion L;subst;[congruence|assumption]).
   destruct (IH x H T (le_S_n _ _ F)) as [A [B D]]. split;[exact A|].
   split;[exact (le_S _ _ B)|exact D].
Qed.
Theorem inward_pair source floor top l r :
 floor<=top -> top<=length source -> seam source top=true ->
 l<=top -> r<=top ->
 let a:=inward source S (Nat.max floor l) in
 let z:=inward source Nat.pred (Nat.max a r) in
 floor<=a /\ a<=z /\ z<=top /\ seam source a=true /\ seam source z=true.
Proof.
 intros F H T L R a z.
 assert (M:top<=Nat.max floor l+length source) by (rewrite comm;exact (trans H (plus_left _ _))).
 pose proof (advance_until source top (length source) (Nat.max floor l)
    T (max_up F L) M) as [A [B K]].
 fold a in A,B,K.
 pose proof (retreat_until source a (length source) (Nat.max a r) K (left_max _ _)
    (trans (max_up B R) H)) as [X [Y Z]].
 split;[exact (trans (left_max _ _) A)|]. split;[exact X|].
 split;[exact (trans Y (max_up B R))|auto].
Qed.

Fixpoint reservations source ticket floor xs :=
 match xs with
 | []=>floor<=length source
 | Fixed a z _ obs::rest=>
    floor<=a /\ a<=z /\ z<=length source /\ seam source a=true /\ seam source z=true /\
    unchanged ticket obs /\ reservations source ticket z rest
 | Visible _ _ _ obs _::rest=>unchanged ticket obs /\ reservations source ticket floor rest end.
Inductive Bounded source ticket : nat->list Pending->Prop:=
 | endAt : Bounded source ticket (length source) []
 | hold a z w obs top rest :
   a<=z -> seam source a=true -> seam source z=true -> unchanged ticket obs ->
   z<=top ->Bounded source ticket top rest ->
   Bounded source ticket a (Fixed a z w obs::rest)
 | clip l r f obs pinned top rest :
   l<=top -> r<=top -> unchanged ticket obs -> Bounded source ticket top rest ->
   Bounded source ticket top (Visible l r f obs pinned::rest).
Lemma upper_bound source ticket top rest :
 Bounded source ticket top rest ->top<=length source /\ seam source top=true.
Proof.
 intro H. induction H;[split;[apply le_n|apply Middle.end_ok]| |assumption].
 split;[eapply trans;[eassumption|eapply trans;[eassumption|exact (proj1 IHBounded)]]|assumption].
Qed.
Theorem reverse_pass source ticket xs : forall floor,
 reservations source ticket floor xs ->
 let '(cap,ys):=upper xs (length source) in
 exists top,floor<=top /\ cap<=top /\ Bounded source ticket top ys.
Proof.
 induction xs as [|[a z w obs|l r f obs pinned] t IH];intros floor V.
 - exists (length source). split;[exact V|]. split;constructor.
 - destruct V as [A [B [Z [G [D [X T]]]]]].
   specialize (IH z T). cbn [upper]. destruct (upper _ _) as [cap ys].
   destruct IH as [u [U [_ K]]]. exists a. split;[exact A|].
   split;[apply le_n|exact (hold _ _ _ _ _ _ _ _ B G D X U K)].
 - destruct V as [X T]. specialize (IH floor T).
   cbn [upper]. destruct (upper _ _) as [cap ys]. destruct IH as [u [F [C B]]].
   exists u. split;[exact F|]. split.
   + destruct pinned;[exact (trans (RefHistory.minR _ _) C)|exact C].
   + apply clip;[exact (trans (RefHistory.minR _ _) C)|exact (trans (RefHistory.minR _ _) C)|exact X|exact B].
Qed.

Theorem forward_pass source ticket top xs :
 Bounded source ticket top xs ->forall floor, floor<=top ->
 authorizedInputs source ticket floor (bindLeft source floor xs).
Proof.
 intro H. induction H;intros floor L;[exact L| |].
 - pose proof (upper_bound _ _ _ _ H4) as [B _]. cbn [bindLeft authorizedInputs].
   split;[exact L|]. split;[exact H|]. split;[exact (trans H3 B)|]. auto.
 - destruct (upper_bound _ _ _ _ H2) as [B S].
   destruct (inward_pair _ _ _ _ _ L B S H H0) as [A [D [Z [P Q]]]].
   split;[exact A|]. split;[exact D|]. split;[exact (trans Z B)|].
   split;[exact P|]. split;[exact Q|]. split;[exact H1|now apply IHBounded].
Qed.
Theorem actual_bounds source ticket xs :
 reservations source ticket 0 xs ->
 authorizedInputs source ticket 0 (bindRecovery source xs).
Proof.
 intro R. pose proof (reverse_pass source ticket xs 0 R) as H.
 unfold bindRecovery. destruct (upper _ _) as [cap ts]. destruct H as [top [A [_ B]]].
 exact (forward_pass _ _ _ _ B 0 A).
Qed.

(* Decompose the two real passes at an arbitrary occurrence. This also
   covers disjoint edits, repeated text and zero-width input positions. *)
Lemma divide_upper prefix : forall suffix cap,
 snd (upper (prefix++suffix) cap)=
 snd (upper prefix (fst (upper suffix cap)))++snd (upper suffix cap) /\
 fst (upper (prefix++suffix) cap)=fst (upper prefix (fst (upper suffix cap))).
Proof.
 induction prefix as [|h t IH];intros rest cap;[now split|].
 specialize (IH rest cap). cbn [app upper].
 destruct (upper (t++rest) cap) as [right xs].
 destruct (upper rest cap) as [limit ys]. cbn [fst snd] in *.
 destruct (upper t limit) as [top zs]. cbn [fst snd] in IH.
 destruct IH as [-> ->]. destruct h;now split.
Qed.

Fixpoint boundaryAfter s floor xs :=
 match xs with
 | []=>floor
 | Fixed _ z _ _::t=>boundaryAfter s z t
 | Visible a z _ _ _::t=>
    let l:=inward s S (Nat.max floor a) in
    boundaryAfter s (inward s Nat.pred (Nat.max l z)) t end.
Lemma divide_forward s pre : forall floor tail,
 bindLeft s floor (pre++tail)=
 bindLeft s floor pre++bindLeft s (boundaryAfter s floor pre) tail.
Proof. induction pre as [|[a z w o|a z f o k] t IH];intros;cbn;[reflexivity|now rewrite IH|now rewrite IH]. Qed.
Lemma same_size s pre : forall floor top,
 length (bindLeft s floor (snd (upper pre top)))=length pre.
Proof.
 induction pre as [|[a z w o|a z f o k] t IH];intros;[reflexivity| |];
 cbn [upper];assert (Q:forall k,length (bindLeft s k (snd (upper t top)))=length t)
   by (intro j;apply IH);
 destruct (upper t top);cbn [snd bindLeft length] in *;f_equal;apply Q.
Qed.
Fixpoint hiddenEnd xs:=
 match xs with
 | []=>0 | Fixed a z _ _::t=>Nat.max (Nat.max a z) (hiddenEnd t)
 | Visible _ _ _ _ _::t=>hiddenEnd t end.
Lemma previous_bounded s limit pre : forall floor cap,
 limit<=length s ->seam s limit=true -> floor<=limit ->cap<=limit ->
 hiddenEnd pre<=limit ->
 let '(top,clipped):=upper pre cap in
 top<=limit /\ boundaryAfter s floor clipped<=limit.
Proof.
 induction pre as [|[a z w o|l r f o pinned] t IH];intros floor cap L T F C E.
 - now split.
 - cbn [hiddenEnd] in E.
   pose proof (trans (FenceLookup.max_l _ _) E) as A.
   pose proof (IH z cap L T (trans (FenceLookup.max_r _ _) A) C
                  (trans (FenceLookup.max_r _ _) E)) as K.
   cbn [upper]. destruct (upper t cap). split;[exact (trans (FenceLookup.max_l _ _) A)|exact (proj2 K)].
 - cbn [hiddenEnd] in E. cbn [upper].
   pose proof (IH floor cap L T F C E) as K.
   destruct (upper t cap) as [u ys] eqn:U.
   destruct K as [B _]. pose proof (inward_pair s floor limit (Nat.min l u) (Nat.min r u)
     F L T (trans (RefHistory.minR _ _) B) (trans (RefHistory.minR _ _) B)) as P.
   cbv zeta in P. destruct P as [_ [_ [Z _]]].
   split;[destruct pinned;[exact (trans (RefHistory.minR _ _) B)|exact B]|].
   specialize (IH _ cap L T Z C E). rewrite U in IH. exact (proj2 IH).
Qed.
Lemma locked s dir i: seam s i=true->inward s dir i=i.
Proof. intro T. unfold inward. destruct (length s);[reflexivity|]. cbn [scan]. now rewrite T. Qed.
Lemma cap_before a b: a<=b->Nat.min a b=a.
Proof. intro T. apply both_way;[apply RefHistory.minL|now apply RefHistory.lowerMin]. Qed.

(* Exclusive even if all ordinary glyph locations on the left are wrong.
   The two obstruction tests read only the original cuts and fixed notes.
   Neither the new payload nor the published result enters them. *)
Definition available s pre a z post:=
 andb (andb (andb (Nat.leb (hiddenEnd pre) a) (Nat.leb a z))
             (andb (Nat.leb z (length s)) (Nat.leb z (fst (upper post (length s))))))
      (andb (seam s a) (seam s z)).
Theorem reserved_position s pre a z f o post:
 available s pre a z post=true->
 let requests:=pre++Visible a z f o true::post in
 exists prior more,bindRecovery s requests=prior++input a z None (f a z) o::more /\
                    length prior=length pre.
Proof.
 unfold available. intros [[[P A]%andb_iff [L Z]%andb_iff]%andb_iff [F T]%andb_iff]%andb_iff.
 apply le_bool in P,A,L,Z. unfold bindRecovery. rewrite (proj1 (divide_upper _ _ _)).
 cbn [upper]. destruct (upper post (length s)) as [cap after_] eqn:C. cbn [fst snd] in Z|-*.
 rewrite (cap_before _ _ Z), (cap_before _ _ (trans A Z)).
 rewrite divide_forward.
 pose proof (previous_bounded s a pre 0 a (trans A L) F (le_0_n _) (le_n _) P) as R.
 assert (K:boundaryAfter s 0 (snd (upper pre a))<=a)
    by (destruct (upper pre a);exact (proj2 R)).
 cbn [bindLeft]. rewrite (max_forward K),(locked s S a F),(max_forward A),(locked s Nat.pred z T).
 eexists; eexists. split;[reflexivity|apply same_size].
Qed.
