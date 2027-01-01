(* A metric can cross the IME gap. A colour cannot. Prove coverage for
   every coordinate in the native ordering, independently of zoom and
   how often a run was split by the shaper. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Bridge Selection Damage Restriction DecorationProgram.
Require Adjacent FenceLookup PageSplice DelimiterCuts.

Definition atInk line layer color x s :=
 row s=line /\ kind s=layer /\ ink s=color /\ low s<=x /\ x<high s.
Fixpoint visible line layer color x xs:Prop:=
 match xs with []=>False|h::t=>atInk line layer color x h \/ visible line layer color x t end.
Definition sameArea a b :=
 forall line layer color x,visible line layer color x a <->visible line layer color x b.
Lemma split_area line layer color x a b :
 visible line layer color x (a++b) <->
 visible line layer color x a \/ visible line layer color x b.
Proof. induction a;cbn [app visible];[tauto|rewrite IHa;tauto]. Qed.
Fixpoint aligned r k a xs :Prop:=
 match xs with []=>True|h::t=>
 row h=r /\ kind h=k /\ a<=low h /\ aligned r k (low h) t end.
Definition ordered xs:=forall l a b t,xs=l++a::b::t ->
 (row a=row b ->kind a=kind b ->low a<=low b).
Lemma marks a b: sameBand a b=true <-> row a=row b /\ kind a=kind b.
Proof.
 unfold sameBand. rewrite andb_iff. split.
 - intros [H K]. split;apply eqb_true;assumption.
 - intros [-> ->]. now rewrite !self_equal.
Qed.
Definition withEdge h z r:=segment (row h) (kind h) (low h) z (ink h) r.
Lemma overlap h r z a l k c x :
 row h=row a ->kind h=kind a ->ink h=ink a ->low h<=low a ->low a<=z ->
 atInk l k c x (withEdge h (Nat.max z (high a)) r) <->
 atInk l k c x (withEdge h z r) \/ atInk l k c x a.
Proof.
 intros R K C A B. unfold withEdge,atInk. cbn [row kind ink low high].
 rewrite <-R,<-K,<-C. split.
 - intros [X [Y [Z [L H]]]]. destruct (Adjacent.before_or_at x z) as [D|D];[left;auto|].
   right. assert (V:x<high a).
   { destruct (Adjacent.before_or_at x (high a)) as [F|F];[exact F|].
     exfalso. exact (no_cycle (trans H (max_up D F))). }
   repeat split;try assumption. exact (trans B D).
 - intros [[X [Y [Z [L H]]]]|[X [Y [Z [L H]]]]];repeat split;try assumption.
   + exact (trans H (FenceLookup.max_l _ _)).
   + exact (trans A L).
   + exact (trans H (FenceLookup.max_r _ _)).
Qed.

Lemma relax r k a b t:a<=b ->aligned r k b t ->aligned r k a t.
Proof.
 intros L H. destruct t;[exact I|].
 destruct H as [X [Y [Z T]]]. exact (conj X (conj Y (conj (trans L Z) T))).
Qed.
Lemma collapsed xs:forall h z r,
 aligned (row h) (kind h) (low h) xs ->
 let '(b,more):=edge (ink h) z xs in
 length more<=length xs /\
 aligned (row h) (kind h) (low h) more /\
 sameArea (withEdge h b r::more) (withEdge h z r::xs).
Proof.
 induction xs as [|a t IH];intros h z r V.
 { split;[apply le_n|]. split;[exact I|]. intros i k c x. reflexivity. }
 cbn [edge]. destruct (andb _ _) eqn:E.
 - apply andb_iff in E as [C D]. apply eqb_true in C. apply le_bool in D.
   destruct V as [R [K [A T]]].
   specialize (IH h (Nat.max z (high a)) r (relax _ _ _ _ _ A T)).
   destruct (edge _ _ _) as [b more].
   destruct IH as [B [M X]]. split;[apply le_S;exact B|]. split;[exact M|].
   intros i k c x. rewrite (X i k c x). cbn [visible].
   rewrite (overlap h r z a i k c x (eq_sym R) (eq_sym K) (eq_sym C) A D). tauto.
 - split;[constructor|]. split;[exact V|intros i k c x;reflexivity].
Qed.
Lemma paint_area fuel:forall r k p xs rule_,length xs<=fuel ->aligned r k p xs ->
 sameArea (paint fuel rule_ xs) xs.
Proof.
 induction fuel as [|n IH];intros r k p [|h t] rule_ R A;try solve [intros i l c x;reflexivity|change (S (length t)<=0) in R;inversion R].
 change (S (length t)<=S n) in R. apply le_S_n in R.
 destruct A as [<- [<- [_ T]]].
 pose proof (collapsed t h (high h) rule_ T) as H.
 cbn [paint]. destruct (edge _ _ _) as [z more]. destruct H as [L [K M]].
 specialize (IH _ _ _ _ rule_ (trans L R) K).
 intros i l c x. specialize (M i l c x).
 cbn [visible]. rewrite (IH i l c x). exact M.
Qed.
Lemma suffix_order xs:forall t,ordered (xs++t) ->ordered t.
Proof.
 intros t H l a b more E. apply (H (xs++l) a b more). now rewrite E,app_assoc.
Qed.
Lemma measured xs bridge:forall h z r,ordered (h::xs) ->
 let '(joined,chosen,rest):=measure bridge h z r xs in
 xs=joined++rest /\ aligned (row h) (kind h) (low h) joined /\
 weight r<=weight chosen /\ (kind h=0 ->y r<=y chosen).
Proof.
 induction xs as [|a t IH];intros h z r H;cbn [measure];
   [repeat split;constructor|].
 destruct (orb _ _) eqn:B;[repeat split;constructor|].
 assert (S:sameBand h a=true) by (destruct (sameBand _ _);[reflexivity|discriminate]).
 apply marks in S as [C K].
 assert (L:low h<=low a) by exact (H [] h a t eq_refl C K).
 specialize (IH a (Nat.max z (high a)) (combine (kind h) r (stroke a))
   (suffix_order [h] _ H)).
 assert (T:forall edge rule,measure bridge a edge rule t=measure bridge h edge rule t).
 { clear -C K. destruct h as [r k b c i s],a as [rr kk bb cc ii ss];cbn [row kind] in C,K. subst.
   induction t;intros u v;[reflexivity|].
   cbn [measure]. unfold sameBand. cbn [row kind]. now rewrite IHt. }
 rewrite T in IH. destruct (measure _ _ _ _ _) as [[js v] rest].
 destruct IH as [E [A [W Y]]]. split;[now rewrite E|].
 split;[cbn [aligned];rewrite C,K;auto|].
 split;[exact (trans (FenceLookup.max_l _ _) W)|].
 intro Z. specialize (Y (eq_trans (eq_sym K) Z)). rewrite Z in Y.
 exact (trans (FenceLookup.max_l _ _) Y).
Qed.

Theorem all_runs fuel bridge : forall xs,length xs<=fuel ->ordered xs ->
 sameArea (publish fuel bridge xs) xs.
Proof.
 induction fuel as [|n IH];intros [|h t] B O;
    try solve [intros i k c x;reflexivity|change (S (length t)<=0) in B;inversion B].
 pose proof (measured t bridge h (high h) (stroke h) O) as H.
 cbn [publish]. destruct (measure _ _ _ _ _) as [[joined r] more].
 destruct H as [-> [A _]].
 change (S (length (joined++more))<=S n) in B.
 apply le_S_n in B. rewrite length_app,comm in B.
 specialize (IH more (trans (plus_left _ _) B)
    (suffix_order (h::joined) more O)).
 assert (P:aligned (row h) (kind h) (low h) (h::joined)) by (cbn [aligned];auto).
 pose proof (paint_area (S (length joined)) (row h) (kind h) (low h) (h::joined) r (le_n _) P) as F.
 intros i k c x. rewrite split_area,(IH i k c x),(F i k c x).
 exact (iff_sym (split_area _ _ _ _ (h::joined) more)).
Qed.
Corollary output_iff bridge xs i k c x:ordered xs ->
 visible i k c x (publish (length xs) bridge xs) <->visible i k c x xs.
Proof. intro O. exact (all_runs (length xs) bridge xs (le_n _) O i k c x). Qed.
Theorem gap_not_painted bridge xs x:ordered xs ->
 (forall i k c,~visible i k c x xs) ->
 forall i k c,~visible i k c x (publish (length xs) bridge xs).
Proof. intros O H i k c. now rewrite output_iff by exact O. Qed.
Print Assumptions all_runs.
Print Assumptions output_iff.
Print Assumptions gap_not_painted.
