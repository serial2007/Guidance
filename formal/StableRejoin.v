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
Theorem stable_content prefix removed inserted suffix cuts :
  let partial:=refresh prefix removed inserted suffix in
  let old:=flat_map raw (prefix++removed++suffix) in
  let spellingAfter:=splice old (length (flat_map raw prefix))
        (length (flat_map raw removed)) (flat_map raw inserted) in
  flat_map spelling (protectAll partial)=readFile (pieces cuts spellingAfter).
Proof. cbn zeta. rewrite read_pieces,rejoin_all. exact (proj1 (exact_write prefix removed inserted suffix)). Qed.
Print Assumptions rejoin_all.
Print Assumptions stable_content.

(* The recovered object is the exact payload and display flag, not a
   placeholder. The old unmatched expression does not supply an object. *)
Definition mathObject d display (s:Text) :=
  let data:=skipn (length (beginToken d display)) s in
  match closeAt d display data with
  | None=>None
  | Some n=>Some (display,firstn n data) end.
Theorem math_rejoins d display body cuts :
  Body d display body ->
  let old:=openPart d display body in
  let new:=splice old (length old) 0 (endToken d display) in
  mathObject d display old=None /\
  mathObject d display new=Some (display,body) /\
  mathObject d display (readFile (pieces cuts new))=Some (display,body).
Proof.
  intro valid. cbn zeta. rewrite read_pieces,repair_source.
  destruct (supply_end valid) as [missing found]. specialize (found []).
  rewrite append_nil in found.
  unfold mathObject,fixedPart,openPart. rewrite <-app_assoc,!drop_prefix,missing,found,keep_prefix.
  repeat split.
Qed.
Print Assumptions math_rejoins.

(* Once a new frame and its tail share an edit, the closing structural
   unit is internal. It does not have to be the last unit of the input. *)
Fixpoint separators n :Text := match n with 0=>[] | S k=>8233::separators k end.
Lemma through_empty n : forall pos t, opening pos (separators n++t)=opening (pos+n) t.
Proof. induction n;intros;[now rewrite <-plus_n_O|]. cbn [separators app].
  change (opening (S pos) (separators n++t)=opening (pos+S n) t).
  now rewrite IHn,<-plus_n_Sm.
Qed.
Theorem retained_frame n p inside tail :
  let text:=separators n++64976::inside++64977::tail in
  let stop:=p+length text in
  let closing:=S (p+n)+length inside in
  opening p text=Some (p+n) /\ fullFrame p stop (p+n) closing=true.
Proof.
  intros text stop closing. unfold text. rewrite through_empty. split.
  - change ((if andb (Nat.eqb 64976 64976) (Nat.ltb 0 (length (inside++64977::tail)))
             then Some (p+n) else None)=Some (p+n)).
    rewrite self_equal. now destruct inside.
  - assert (N:length (separators n)=n) by (induction n;cbn;congruence).
    unfold fullFrame,stop,text,closing. rewrite le_plus,length_app,N.
    cbn [length andb]. rewrite length_app. cbn [length].
    unfold Nat.ltb. rewrite <-!plus_n_Sm,!assoc. apply le_plus.
Qed.
Theorem append_owned old payload :
  appendFrame old payload=old++payload /\
  splice (appendFrame old payload) (length old) (length payload) []=old.
Proof.
  unfold appendFrame.
  pose proof (empty_owner old [] payload) as W. rewrite !append_nil in W.
  rewrite W. split;[reflexivity|].
  pose proof (write_exact old payload [] []) as D. now rewrite !append_nil in D.
Qed.
Print Assumptions retained_frame.
Print Assumptions append_owned.
