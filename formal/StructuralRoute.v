(* Missing a block partition delegates to the existing structural
   proposal path. A draft is eligible there only through a fresh read. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Rendering NativeEdit StringEditor
  Rank Balance Selection Damage OwnerPath OwnerReplay StructuralProgram.
Set Implicit Arguments.

Definition visibleGrid pure t :=
 (gridKey t,if pure:bool then [] else layout t).
Lemma grid_keys pure xs ys :
 sameGrids pure xs ys=true <-> map (visibleGrid pure) xs=map (visibleGrid pure) ys.
Proof.
 revert ys. induction xs as [|x xs IH];intros [|y ys];try solve [now split|split;discriminate].
 cbn [sameGrids map]. split.
 - intro H. apply andb_iff in H as [H R]. apply andb_iff in H as [A L].
   apply equal_iff in A. apply IH in R. rewrite R.
   unfold visibleGrid. rewrite A. destruct pure;[reflexivity|].
   cbn [orb] in L. apply equal_iff in L. now rewrite L.
 - intro E. unfold visibleGrid in E. injection E as Y X A B R. apply andb_iff. split;[|now apply IH].
   apply andb_iff.
   split;[apply equal_iff;unfold gridKey;now rewrite Y,X,A|]. destruct pure;[reflexivity|]. now apply equal_iff.
Qed.

Definition agreesWith pure a b :=
 rawText a=rawText b /\ rows a=rows b /\ rows a<>[] /\
 map (visibleGrid pure) (tables a)=map (visibleGrid pure) (tables b).
Theorem equivalent_iff pure a b : equivalent pure a b=true <-> agreesWith pure a b.
Proof.
 unfold equivalent,renderGate,agreesWith. split.
 - intro H. apply andb_iff in H as [L R]. apply andb_iff in L as [T _].
   apply andb_iff in R as [G U]. apply equal_iff in T. apply grid_keys in G.
   apply same_owner_iff in U as [Y N]. auto.
 - intros [T [U [N G]]]. apply andb_iff. split;apply andb_iff;split.
   + now apply equal_iff.
   + rewrite U. apply self_equal.
   + now apply grid_keys.
   + apply same_owner_iff. auto.
Qed.

Theorem structural_iff current sized hit draft candidate :
 structuralSpelling current sized hit draft=Some candidate <->
 current=true /\ sized=true /\ draft=Some candidate /\ hit candidate=true.
Proof.
 unfold structuralSpelling. split.
 - destruct current,sized;try discriminate. destruct draft as [x|];[|discriminate].
   cbn [andb]. destruct (hit x) eqn:E;[|discriminate].
   intro H. injection H as H. subst x. auto.
 - intros [-> [-> [-> A]]]. now rewrite A.
Qed.

(* Rejected attempts carry the exact live export to recovery. Only
   a successful replay of the very same wire gives a staging candidate. *)
Definition replayed (check:Text->bool) (output:Text) (r:Offer) :=
 if snd r then check (fst r)=true else fst r=output.

Lemma try_replay check output wire more :
 replayed check output more -> replayed check output (tryWire check wire more).
Proof.
 intros A. destruct wire as [x|];[|exact A]. cbn [tryWire].
 destruct (check x) eqn:E;[exact E|exact A].
Qed.

Theorem baseline_replay old prev visible text output absent a check :
 replayed check output (baselineOffer old prev visible text output absent a check).
Proof.
 unfold baselineOffer. destruct (directOutput _ _ _ _ _ _).
 - unfold replayed. cbn. now destruct (check output).
 - assert (M:replayed check output (output,false)) by reflexivity.
   assert (I:replayed check output
     (if orb (equal visible text) (negb (balanced a output)) then (output,false)
      else if insertionsOnly a then tryWire check (expanded a) (output,false) else (output,false))).
   { destruct (orb _ _);[exact M|]. destruct (insertionsOnly a);auto using try_replay. }
   destruct (equal visible text) eqn:E; [|apply try_replay,try_replay];
    destruct (merged a) as [x|];try exact I;
    destruct (orb (equal x output) (balanced a x)); [apply try_replay| |apply try_replay| ];exact I.
Qed.

Lemma cell_cut check x rest :
 (forall y,rest=Some y->check y=true) ->
 forall y,checkedWire check x rest=Some y->check y=true.
Proof.
 intro R. destruct x as [z|];[|exact R]. cbn [checkedWire].
 destruct (check z) eqn:E;[|exact R]. intros y H. now injection H as <-.
Qed.

Theorem literal_replay c check :
 forall y,cellOffer c check=Some y->check y=true.
Proof.
 unfold cellOffer. destruct (andb _ _);[|intros;discriminate].
 destruct (protect c);[|apply cell_cut,cell_cut];
 destruct (escaped c);try apply cell_cut,cell_cut;intros;discriminate.
Qed.

Theorem body_replay hit b :
 replayed hit (liveExport b)
   (projectBody hit b).
Proof.
 unfold projectBody. destruct (cellOffer _ _) as [cell|] eqn:C.
 - exact (literal_replay _ _ C).
 - destruct (structuralSpelling _ _ _ _) as [wire|] eqn:S.
   + apply structural_iff in S as [_ [_ [_ R]]]. exact R.
   + apply try_replay. destruct (andb _ _) eqn:E.
     * now apply andb_iff in E as [_ R].
     * apply baseline_replay.
Qed.

Theorem stage_replay hit b noTables :
 let result:=projectBody hit b in
 stageable result noTables (editText b) (beforeText b) (sourceWire b)=true ->
 hit (fst result)=true /\
 (noTables=false -> editText b<>beforeText b -> fst result<>sourceWire b).
Proof.
 intro r. pose proof (body_replay hit b) as H. fold r in H.
 unfold stageable. intro K. apply andb_iff in K as [A S].
 split.
 - unfold replayed in H. now rewrite A in H.
 - intros -> D E. rewrite E in S.
   assert (X:equal (sourceWire b) (sourceWire b)=true) by now apply equal_iff.
   rewrite X in S. destruct (equal (editText b) (beforeText b)) eqn:Y;[|discriminate].
   now apply equal_iff in Y.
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
Print Assumptions baseline_replay.
Print Assumptions literal_replay.
Print Assumptions body_replay.
Print Assumptions stage_replay.
Print Assumptions no_widen.
Print Assumptions exact_inner.
