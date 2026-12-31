(* The editable column of an object is not its source extent. Translate
   the receipt using the original map only after the Qt extent has been
   narrowed. Missing anchors are None; they never designate offset zero. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Native NativeEdit StringEditor
  Rank Rendering Balance Damage Selection Restriction Notice QtSliceProgram QtSlices
  LocationLoop DelimiterLocation DelimiterCuts OwnerKernel OwnerPath QtOwnership.
Set Implicit Arguments.

Lemma complete_iff lo a z hi size erase :
  completeCut lo a z hi size erase=true <->
  lo<=a /\ a<=z /\ z<=hi /\ hi<=size /\ (if erase then a<z else a=z).
Proof.
  unfold completeCut. split.
  - intro H. apply andb_iff in H as [H E]. apply andb_iff in H as [H S].
    apply andb_iff in H as [H R]. apply andb_iff in H as [L M].
    repeat split;try (apply le_bool;assumption).
    destruct erase;[apply le_bool|apply eqb_true];exact E.
  - intros [L [M [R [S E]]]]. apply le_bool in L,M,R,S.
    rewrite L,M,R,S. destruct erase;[apply le_bool in E;exact E|subst;apply self_equal].
Qed.

Definition prior size pos (column:nat->option Token) :=
 if Nat.eqb pos 0 then Some 0 else
 match column (pos-1) with Some t=>if Nat.ltb (last t) size then Some (S (last t)) else None
                     | None=>None end.
Definition following size visible stop (column:nat->option Token) :=
 if Nat.ltb stop visible then
   match column stop with Some t=>if Nat.ltb (first t) size then Some (first t) else None
                     | None=>None end else Some size.

Theorem cut_sound size visible pos n column c :
  replacement size visible pos n column=Some c ->
  permits 0 visible pos n=true /\
  prior size pos column=Some (low c) /\ following size visible (pos+n) column=Some (high c) /\
  low c<=beginAt c /\ past c<=high c /\ high c<=size /\
  ((n=0 /\ beginAt c=past c) \/
   (0<n /\ beginAt c<past c /\ exists x y,
      column pos=Some x /\ column (pos+n-1)=Some y /\
      beginAt c=first x /\ past c=S (last y))).
Proof.
  unfold replacement. destruct (permits 0 visible pos n);[|discriminate].
  cbn zeta. fold (prior size pos column). fold (following size visible (pos+n) column).
  destruct (prior size pos column) as [l|];[|discriminate].
  destruct (following size visible (pos+n) column) as [h|];[|discriminate].
  destruct n as [|n].
  - cbn [Nat.eqb]. unfold checkedCut. destruct (completeCut _ _ _ _ _ _) eqn:E;[|discriminate].
    intro H. injection H as H. subst c. apply complete_iff in E as [L [_ [R [U _]]]].
    cbn [low high past beginAt]. repeat split;auto.
  - cbn [Nat.eqb]. destruct (column pos) as [x|] eqn:A;[|discriminate].
    destruct (column (pos+S n-1)) as [y|] eqn:B;[|discriminate].
    unfold checkedCut. destruct (completeCut _ _ _ _ _ _) eqn:E;[|discriminate].
    intro H. injection H as H. subst c. apply complete_iff in E as [L [_ [R [U T]]]].
    cbn [low high past beginAt]. repeat split;try assumption.
    right. split;[apply le_n_S,le_0_n|]. split;[exact T|]. now exists x,y.
Qed.

Theorem no_shared_left size visible pos n column c :
  replacement size visible (S pos) n column=Some c -> 0<n ->
  forall x y, column pos=Some x -> column (S pos)=Some y -> last x<first y.
Proof.
  intros C N x y X Y. apply cut_sound in C as [_ [L [_ [A [_ [_ B]]]]]].
  destruct B as [[E _]|[_ [_ [u [v [P [_ [Q _]]]]]]]];[subst;inversion N|].
  unfold prior in L. cbn [Nat.eqb Nat.sub] in L. assert (M:pos-0=pos) by now destruct pos. rewrite M,X in L.
  destruct (Nat.ltb _ _) in L;[|discriminate]. injection L as L.
  rewrite Y in P. injection P as P. subst u. unfold lt. now rewrite L,<-Q.
Qed.

(* Derive a physical replacement with no proposed endpoints. The two
   columns used for the cut may denote the very same multi-unit token. *)
Theorem cut_complete size visible pos n column x y l h :
  permits 0 visible pos n=true -> n<>0 ->
  prior size pos column=Some l -> following size visible (pos+n) column=Some h ->
  column pos=Some x -> column (pos+n-1)=Some y ->
  l<=first x -> first x<S (last y) -> S (last y)<=h -> h<=size ->
  replacement size visible pos n column=Some (cut l (first x) (S (last y)) h).
Proof.
  intros P N L R A B X Y Z U. unfold replacement. rewrite P. cbn zeta.
  fold (prior size pos column). fold (following size visible (pos+n) column).
  rewrite L,R,(MathScope.lit_false N),A,B. unfold checkedCut.
  assert (W:first x<=S (last y)) by (eapply trans;[apply le_S,le_n|exact Y]).
  rewrite (proj2 (complete_iff _ _ _ _ _ true) (conj X (conj W (conj Z (conj U Y))))).
  reflexivity.
Qed.

Definition toRaw limit p l n k r tail markOld markNew size columns :=
 let visible:=p+l+n+r+tail in
 match route limit visible (p+l+k+r+tail) (p+l) (p+l+n) p
       (notified (l+n+r) markOld) (notified (l+k+r) markNew) with
 | Some g=>replacement size visible (oldStart g) (removed g) columns
 | None=>None end.

Theorem qt_columns limit p l n k r tail mo mn size columns c :
  Nat.leb (p+l+n+r+tail) limit=true ->
  Nat.leb (p+l+k+r+tail) limit=true ->
  (mo=true -> tail=0) -> (mn=true -> tail=0) -> n<>0 ->
  toRaw limit p l n k r tail mo mn size columns=Some c ->
  exists x y, columns (p+l)=Some x /\ columns (p+l+n-1)=Some y /\
    beginAt c=first x /\ past c=S (last y) /\
    low c<=beginAt c /\ beginAt c<past c /\ past c<=high c /\ high c<=size.
Proof.
  intros O N A B H. unfold toRaw. rewrite (@qt_to_gap limit p l n k r tail mo mn O N A B (or_introl H)).
  cbn [oldStart removed]. intro C.
  apply cut_sound in C as [_ [_ [_ [X [Y [Z [[E _]|[_ [G [x [y T]]]]]]]]]]];[contradiction|].
  exists x,y. destruct T as [L [R [Q U]]]. auto 10.
Qed.
Print Assumptions cut_sound.
Print Assumptions no_shared_left.
Print Assumptions cut_complete.
Print Assumptions qt_columns.
