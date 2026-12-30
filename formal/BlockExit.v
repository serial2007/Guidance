(* Table cell positions and hit-test rectangles are Qt observations.
   A table end marker and a fence payload end are different coordinates.
   Neither is a source offset. All strings, including the text after the
   block and any pending undo/redo history, are arbitrary. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender TypingProgram BlockExitProgram.

Lemma below_end i tail : Nat.ltb i (i+S tail)=true.
Proof. induction i; [reflexivity|exact IHi]. Qed.
Lemma plus_one i : i+1=S i.
Proof. induction i;cbn;congruence. Qed.

(* Every position inside the same frame is mapped via its right marker,
   including an empty cell in a table which ends the document. *)
Theorem frame_landing h prefix cells suffix selection pos flag :
  let body:=prefix++cells in
  let s:=display h (body++64977::suffix) selection pos flag in
  let p:=length body in
  frameStop s p=display h (body++64977::suffix) (S p) (S p) flag.
Proof.
  intros body s p. unfold frameStop,canLand,afterFrame,reveal,s,p.
  cbn [visibleUnits sourceState dirty]. rewrite length_app.
  cbn [length]. rewrite below_end,plus_one. reflexivity.
Qed.

Fixpoint payload (xs:list Text) : Text :=
  match xs with []=>[] | x::rest=> LF::(x++payload rest) end.

(* A cached rank may skip an initial part of a run. Scanning from that
   position must reach the same edge, even for consecutive empty rows. *)
Lemma run_end xs : forall pre:Text,
  walkFence (length pre) xs=length (pre++payload xs).
Proof.
  induction xs as [|x rest IH]; intro pre.
  - cbn. induction pre;cbn;congruence.
  - cbn [walkFence payload].
    replace (length pre + S (length x)) with (length (pre++LF::x))
      by (rewrite length_app;reflexivity).
    rewrite IH, <-app_assoc. reflexivity.
Qed.
Theorem all_rows pre xs ys :
  walkFence (length pre) (xs++ys)=walkFence (length (pre++payload xs)) ys.
Proof.
  rewrite <-run_end. generalize (length pre). clear pre.
  induction xs;cbn;intros;auto.
Qed.

Theorem code_landing h prefix remaining suffix selection pos flag following :
  let body:=prefix++payload remaining in
  let s:=display h (body++suffix) selection pos flag in
  let p:=S (length body) in
  codeStop s (walkFence (length prefix) remaining) following=
    display h (body++(if createStop following then LF::suffix else suffix)) p p flag.
Proof.
  intros body s p. rewrite run_end. fold body.
  unfold codeStop,reveal,s. cbn [sourceState visibleUnits dirty].
  destruct (createStop following); [rewrite empty_owner|]; reflexivity.
Qed.
Theorem click_any_row pre xs ys s next :
  codeStop s (walkFence (length (pre++payload xs)) ys) next=
  codeStop s (walkFence (length pre) (xs++ys)) next.
Proof. now rewrite all_rows. Qed.
Theorem tail_without_LF h prefix anchor pos flag :
  codeStop (display h (prefix++[]) anchor pos flag) (length prefix) EndOfView=
    display h (prefix++[LF]) (S (length prefix)) (S (length prefix)) flag.
Proof. unfold codeStop,reveal. cbn [visibleUnits dirty sourceState createStop needsStop].
  rewrite empty_owner. reflexivity. Qed.

Inductive Move := Table (last:nat) | Fence (last:nat) (next:Following).
Definition move s command :=
  match command with Table p=>frameStop s p | Fence p k=>codeStop s p k end.
Fixpoint navigate s commands :=
  match commands with []=>s | e::es=>navigate (move s e) es end.
Theorem every_move commands : forall s,
  sourceState (navigate s commands)=sourceState s /\ dirty (navigate s commands)=dirty s.
Proof.
  induction commands as [|e es IH];intro s;[now split|].
  cbn [navigate]. rewrite (proj1 (IH _)),(proj2 (IH _)).
  destruct e;[unfold move,frameStop;destruct (canLand _ _)|];now split.
Qed.
Theorem navigation_reopen actions s cuts :
 readFile (pieces cuts (now (sourceState (navigate s actions))))=now (sourceState s).
Proof. now rewrite read_pieces,(proj1 (every_move actions s)). Qed.

(* The first authored value, including its separators, is paid for by
   that input. Both native Written endpoints name the same source cut. *)
Theorem outside_insert past future left right value :
  let h:=history past (left++right) future in
  let next:=atStop value (length left) h in
  now next=left++value++right /\
  now (undo next)=left++right /\ redo (undo next)=next.
Proof.
  intros h next. unfold next,atStop. split.
  - cbn [h now push]. apply empty_owner.
  - split;[apply undo_push|apply redo_push].
Qed.
Print Assumptions frame_landing.
Print Assumptions code_landing.
Print Assumptions click_any_row.
Print Assumptions navigation_reopen.
Print Assumptions outside_insert.

(* The virtual paragraph is a view overlay. Exhausting the transition
   removes its single separator exactly. Empty final code lines are data
   in [prefix] and cannot be taken by the inverse. *)
Theorem leave_unused h prefix suffix a p changed next :
 createStop next=true ->
 let s:=display h (prefix++suffix) a p changed in
 let open_:=codeStop s (length prefix) next in
 removeStop open_ (length prefix)=prefix++suffix /\
 sourceState open_=h /\ dirty open_=changed.
Proof.
 intros H s opened. split;[|now split].
 unfold removeStop,opened,codeStop,reveal,s. rewrite H.
 cbn [visibleUnits]. rewrite empty_owner.
 exact (write_exact prefix [LF] suffix []).
Qed.
Theorem empty_cell_and_empty_code h a p d :
 let focus:=display h (64977::[]) a p d in
 caretAt (frameStop focus 0)=1 /\
 caretAt (codeStop (display h [] a p d) 0 EndOfView)=1.
Proof. now split. Qed.
Print Assumptions leave_unused.
