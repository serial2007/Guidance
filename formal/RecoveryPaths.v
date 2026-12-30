(* Compose syntax evidence with the live -> queued -> revisited branches
   of Editor::leaveSourceLine. No file-wide "healthy" bit. Sources on
   either side of a repair may independently be malformed. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor FenceProgram FenceLexer Paste
    ScopeProgram ScopeNative Scopes RepairKernel RecoveryProgram Recovery
    ContainerRepairProgram ContainerRepair MathProgram MathScope MathRepair
    InlineProgram InlineScope InlineRepair StyleRepair.
Set Implicit Arguments.

Definition oneVerdict inGrid repaired :=
  revisit (deliveredEvent inGrid true) repaired false 1 2 1 true repaired 1.
Lemma one_normal inGrid : oneVerdict inGrid false=Install.
Proof. now destruct inGrid. Qed.
Lemma one_unresolved inGrid : oneVerdict inGrid true=Stay.
Proof. now destruct inGrid. Qed.
Theorem every_class inGrid broken :
  revisit (stationary inGrid) broken false 1 2 1 true broken 1=Wait /\
  revisit (returned inGrid) broken false 1 2 1 true broken 1=Wait /\
  showsRepair true broken (oneVerdict inGrid broken)=broken.
Proof. destruct inGrid,broken; repeat split. Qed.

(* An actual nested opener and closer, with arbitrary intervening source
   rows, not a synthetic paragraph substituted between the endpoints. *)
Theorem code_cycle unicode depth wave text cuts a b z neighbours :
  let data:=physical text in
  let w:=widthFor wave 0 (map rowText data) in
  let op:=header depth wave w in
  let s:=flatten (rows op (map (content depth) data)) in
  let h:=history [] s [] in
  let closer:=content depth (delimiter wave w) in
  let changed:=edit h (EditRender.Replace (length s) 0 (LF::closer)) in
  let flag:=fun src=>firstRepair false a b z neighbours (repairedRoles unicode src) in
  let peer:=boundPair (ContainerProgram.next (ContainerProgram.scan ContainerProgram.beginScope op))
                      (map (content depth) data) closer in
  flag (now h)=true /\
  revisit (stationary false) true peer 0 0 0 false false (length data)=Wait /\
  revisit (deliveredEvent false true) true peer 0 0 0 false false (length data)=Install /\
  flag (now changed)=false /\ flag (now (undo changed))=true /\
  flag (now (redo (undo changed)))=false /\
  flag (readFile (pieces cuts (now changed)))=false.
Proof.
  intros data w op s h closer changed flag peer.
  pose proof (@projected_roles unicode depth wave text cuts a b z neighbours) as R.
  assert (P:peer=true) by exact (proj1 (nested_peers depth wave data)).
  rewrite P. split;[exact (proj1 R)|]. split;[reflexivity|].
  split;[apply peer_recovered|exact (proj2 R)].
Qed.

(* The repair is derived from the first usable closing token. In a
   field the same signal must be confined to its own paragraph. *)
Theorem math_cell_exit whitespace d m body prose top peer :
  MathRepair.Body d m body -> MathRepair.ink whitespace body=true ->
  let u:=MathRepair.part whitespace d m true (fixedPart d m body) (body++endToken d m) prose in
  fieldEvent (returned true) top peer u=Wait /\
  fieldEvent (deliveredEvent true true) top peer u=Install /\
  snd (solo u)=false.
Proof.
  intros B I u.
  destruct (@MathRepair.repair whitespace d m true body prose B I) as [A [_ [E _]]].
  rewrite A in E. change (solo u=(u,false)) in E.
  split;[reflexivity|]. rewrite cell_decision,E. now split.
Qed.
Theorem display_exit whitespace d body :
  MathRepair.Body d true body -> MathRepair.ink whitespace body=true ->
  let slot:=LF::body in
  let u:=MathRepair.part whitespace d true false (beginToken d true) slot [] in
  let after:=MathRepair.fault whitespace d true (slot++endToken d true) [] in
  snd (solo u)=true /\ oneVerdict false after=Install /\ after=false.
Proof.
  intros B I slot u after.
  destruct (@block_repair whitespace d body B I) as [E [_ [_ [F _]]]].
  change (solo u=(u,true)) in E. change (after=false) in F.
  now rewrite E,F,one_normal.
Qed.

Theorem inline_group_exit tag nested head middle old fresh lost suffix count :
  let prior:=observedGroup tag nested head middle old (Some lost) in
  let now:=observedGroup tag nested head middle fresh None in
  let after:=sweep (S (S (length middle))) 0 false [] suffix in
  sweep 0 0 false [] (prior++suffix)=reportRows true prior++after /\
  revisit (stationary false) true false 0 0 0 false true count=Wait /\
  revisit (deliveredEvent false false) true false 0 0 0 false false count=Install /\
  sweep 0 0 false [] (now++suffix)=reportRows false now++after /\
  map (@snd Unit bool) (reportRows false now)=map (fun _=>false) now.
Proof.
  intros prior now after.
  destruct (event_to_sweep tag nested head middle old fresh lost suffix) as [A B].
  split;[exact A|]. split;[reflexivity|]. split;[apply group_recovered|exact B].
Qed.

Theorem reference_exit previous name target title f start rest :
  let label:=referenceLabel name in
  let clean:=prepareRun previous (hiddenFields f (label::target::title)) in
  let bad:=lineUnit label (wholeLiteral label) 0 in
  sweep start 0 false [] (bad::rest)=(bad,true)::sweep (S start) 0 false [] rest /\
  oneVerdict false (wholeLiteral label)=Stay /\
  clean=label::target::title /\
  oneVerdict false noLiteral=Install /\
  map (@snd Unit bool) (reportRows noLiteral (plainRows clean))=map (fun _=>false) clean.
Proof.
  intros label clean bad.
  destruct (repair_definition previous name target title f start rest) as [A [B [_ C]]].
  split;[exact A|]. unfold label. rewrite missing_destination.
  split;[reflexivity|]. split;[exact B|]. split;[reflexivity|].
  change (map (@snd Unit bool) (reportRows noLiteral (plainRows clean))=map (fun _=>false) clean).
  fold label clean in C. rewrite C. unfold plainRows. clear. generalize clean. intro ls. induction ls;cbn;[reflexivity|now rewrite IHls].
Qed.
Print Assumptions every_class.
Print Assumptions code_cycle.
Print Assumptions math_cell_exit.
Print Assumptions display_exit.
Print Assumptions inline_group_exit.
Print Assumptions reference_exit.
