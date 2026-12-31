(* Missing a block partition delegates to the existing structural
   proposal path. A draft is eligible there only through a fresh read. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Rendering NativeEdit StringEditor
  Rank Balance Selection Damage OwnerPath OwnerReplay StructuralProgram.
Set Implicit Arguments.

Definition visibleGrid pure t :=
 (alignment t,if pure:bool then [] else layout t).
Lemma grid_keys pure xs ys :
 sameGrids pure xs ys=true <-> map (visibleGrid pure) xs=map (visibleGrid pure) ys.
Proof.
 revert ys. induction xs as [|x xs IH];intros [|y ys];try solve [now split|split;discriminate].
 cbn [sameGrids map]. split.
 - intro H. apply andb_iff in H as [H R]. apply andb_iff in H as [A L].
   apply equal_iff in A. apply IH in R. rewrite R.
   unfold visibleGrid. rewrite A. destruct pure;[reflexivity|].
   cbn [orb] in L. apply equal_iff in L. now rewrite L.
 - intro E. unfold visibleGrid in E. injection E as A B R. apply andb_iff. split;[|now apply IH].
   apply andb_iff.
   split;[now apply equal_iff|]. destruct pure;[reflexivity|]. now apply equal_iff.
Qed.

Definition agreesWith pure a b :=
 rawText a=rawText b /\ rows a=rows b /\ rows a<>[] /\
 map (visibleGrid pure) (tables a)=map (visibleGrid pure) (tables b).
Theorem equivalent_iff pure a b : equivalent pure a b=true <-> agreesWith pure a b.
Proof.
 unfold equivalent,agreesWith. split.
 - intro H. apply andb_iff in H as [L R]. apply andb_iff in L as [T _].
   apply andb_iff in R as [G U]. apply equal_iff in T. apply grid_keys in G.
   apply same_owner_iff in U as [Y N]. auto.
 - intros [T [U [N G]]]. apply andb_iff. split;apply andb_iff;split.
   + now apply equal_iff.
   + rewrite U. apply self_equal.
   + now apply grid_keys.
   + apply same_owner_iff. auto.
Qed.

Theorem structural_iff current sized pure view parse draft candidate :
 structuralSpelling current sized pure view parse draft=Some candidate <->
 current=true /\ sized=true /\ draft=Some candidate /\ agreesWith pure view (parse candidate).
Proof.
 unfold structuralSpelling. split.
 - destruct current,sized;try discriminate. destruct draft as [x|];[|discriminate].
   cbn [andb]. destruct (equivalent _ _ _) eqn:E;[|discriminate].
   intro H. injection H as H. subst x. apply equivalent_iff in E. auto.
 - intros [-> [-> [-> A]]]. apply equivalent_iff in A. now rewrite A.
Qed.

(* This checks every optional path other than the separately handled
   literal cell. The general writer remains a total value, not an error. *)
Theorem structural_or_general current sized pure view parse draft sibling old general same :
 let hit:=fun wire=>equivalent pure view (parse wire) in
 let option_:=structuralSpelling current sized pure view parse draft in
 let result:=projectBody None option_ sibling old general same hit in
 agreesWith pure view (parse result) \/ result=general.
Proof.
 intros hit option_ result. unfold result. cbn [projectBody].
 destruct option_ as [x|] eqn:E.
 - left. unfold option_ in E. apply structural_iff in E. tauto.
 - unfold hit. destruct sibling as [text|].
   + destruct (equivalent pure view (parse text)) eqn:C.
     * left. now apply equivalent_iff.
     * destruct (andb _ _) eqn:A;[left|now right].
       apply andb_iff in A as [_ U]. now apply equivalent_iff.
   + destruct (andb _ _) eqn:A;[left|now right].
     apply andb_iff in A as [_ U]. now apply equivalent_iff.
Qed.

Lemma min_exact a z : a<=z -> Nat.min a z=a.
Proof.
 revert z. induction a;intros [|z] H;try reflexivity;[inversion H|].
 cbn. f_equal. apply IHa,le_S_n,H.
Qed.
Lemma clamp_exact a z x : a<=x -> x<=z -> clamp a x z=x.
Proof. intros L U. unfold clamp. now rewrite (min_exact U),max_forward. Qed.
Lemma clamp_bound a z x : a<=z -> a<=clamp a x z /\ clamp a x z<=z.
Proof.
 intro A. unfold clamp. split.
 - generalize (Nat.min x z). clear. induction a;intros [|n];cbn;auto using le_0_n,le_n_S.
 - apply max_up;[exact A|]. clear. revert z. induction x;intros [|z];cbn;auto using le_0_n,le_n_S.
Qed.
Theorem no_widen a z x y erased :
 a<=z -> let '(l,h):=inner a z x y erased in
 a<=l /\ l<=h /\ h<=z /\ (erased=false->h=l).
Proof.
 intro A. unfold inner. set (l:=clamp a _ z).
 assert (L:a<=l /\ l<=z) by (unfold l;now apply clamp_bound).
 destruct erased;[|intuition].
 destruct L as [I J]. pose proof (clamp_bound (match y with Some i=>S i|None=>z end) J).
 intuition congruence.
Qed.
Theorem exact_inner a z x y :
 a<=x -> x<=S y -> S y<=z -> inner a z (Some x) (Some y) true=(x,S y).
Proof.
 intros L B U. unfold inner. rewrite (@clamp_exact a z x L (trans B U)).
 now rewrite (@clamp_exact x z _ B U).
Qed.
Print Assumptions structural_iff.
Print Assumptions structural_or_general.
Print Assumptions no_widen.
Print Assumptions exact_inner.
