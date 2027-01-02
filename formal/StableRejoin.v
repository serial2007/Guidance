(* One rejoin obligation for all markup families. Work on the actual
   scanner's evidence (including structural roles and absolute endpoints).
   Changed nonlocal evidence is part of the new input. Compute the two
   read-only wings, splice just those outputs into the old frame, and
   compare with the whole sweep on the post-edit stream. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit
  ScopeProgram ScopeNative Scopes ScopeBoundaries MathKernel MathProgram MathScope
  MathRepair RecoveryProgram Recovery AppendProgram.
Set Implicit Arguments.

Lemma count_run i xs : length (run i xs)=length xs.
Proof.
  assert (H:owners (run i xs)=xs).
  { destruct xs as [|x xs];[reflexivity|]. unfold run.
    exact (@sweep_cover (x::xs) i 0 false [] ltac:(discriminate)). }
  unfold owners in H. apply (f_equal (@length Unit)) in H.
  now rewrite map_length in H.
Qed.
Lemma take_part {A} (l r:list A) : firstn (length l) (l++r)=l.
Proof. induction l;cbn;congruence. Qed.
Lemma drop_part {A} (l r:list A) : skipn (length l) (l++r)=r.
Proof. induction l;cbn;auto. Qed.
Definition refresh prefix removed inserted suffix :=
  let old:=parseUnits (prefix++removed++suffix) in
  let '(front,leftWing):=beforeRegion prefix in
  let rightWing:=fst (afterRegion suffix) in
  let from:=length prefix+length removed in
  let dest:=length prefix+length inserted in
  let at_:=length front in
  firstn at_ old ++
  run at_ (leftWing++inserted++moveRows from dest rightWing) ++
  moveOutput from dest (skipn (at_+length (leftWing++removed++rightWing)) old).
Theorem rejoin_all prefix removed inserted suffix :
  let from:=length prefix+length removed in
  let dest:=length prefix+length inserted in
  refresh prefix removed inserted suffix =
     parseUnits (prefix++inserted++moveRows from dest suffix).
Proof.
  intros from dest. pose proof (arbitrary_splice prefix removed inserted suffix) as H.
  unfold refresh. destruct (beforeRegion prefix) as [head x],(afterRegion suffix) as [y tail].
  cbn zeta in H. destruct H as [_ [_ [A [B _]]]].
  unfold from,dest. rewrite A,B. cbn [fst].
  assert (C:length head=length (parseUnits head)) by (symmetry;exact (count_run 0 head)).
  assert (T:forall rest, firstn (length head) (parseUnits head++rest)=parseUnits head)
    by (intros;rewrite C;apply take_part).
  rewrite T.
  assert (D:forall rest, skipn (length head+length (x++removed++y))
                    (parseUnits head++run (length head) (x++removed++y)++rest)=rest).
  { intro rest. pose proof (drop_part (parseUnits head++run (length head) (x++removed++y)) rest) as L.
    rewrite length_app,count_run,<-C,<-app_assoc in L. exact L. }
  now rewrite D.
Qed.

(* The recovered object is the exact payload and display flag, not a
   placeholder. The old unmatched expression does not supply an object. *)
Definition mathObject d display (s:Text) :=
  let data:=skipn (length (beginToken d display)) s in
  match closeAt d display data with
  | None=>None
  | Some n=>Some (display,firstn n data) end.

(* Once a new frame and its tail share an edit, the closing structural
   unit is internal. It does not have to be the last unit of the input. *)
Fixpoint separators n :Text := match n with 0=>[] | S k=>8233::separators k end.
