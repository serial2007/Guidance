(* One structural command covers the empty rule header and the
   surviving paragraph. The inverse is computed by the concrete
   fragment replay, including the marker/style and origin identity. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor Rank Balance Restriction NativeEdit
 FragmentState FragmentRange FragmentProgram FragmentReplay AuthoringProgram StopReplay
 RuleProgram RuleOwnerProgram BreakOwnership RuleWrite HorizontalRule.
Require MarkerPaint FrameProgram FrameLifetime PaintPassProgram SourceBlocks
 Automatic QtDelivery SeamReparse.

Definition divider style face :=paragraphOf style (headerStyle face RootBreak) [].
Lemma min_exact a b : a<=b -> Nat.min a b=a.
Proof.
 revert b. induction a;intros [|b] H;try reflexivity;[inversion H|].
 cbn. now rewrite IHa by now apply le_S_n.
Qed.
Lemma caret_replay pre h tail post p :
 p<length (tape (pre++h::tail++post)) -> place pre h tail post p=p.
Proof.
 intro B. unfold place.
 generalize B. generalize (length (tape (pre++h::tail++post))). intros [|n] P;[inversion P|].
 apply min_exact. change (p<=n-0). destruct n;now apply le_S_n.
Qed.

Theorem delete_history pre style face survivor post oldPoint point pair root owner current index src dst :
 let d:=divider style face in
 let old:=pre++d::survivor::post in let now:=pre++survivor::post in
 oldPoint<length (tape old) -> point<length (tape now) ->
 let view:=shown now (requireSide pair) current index point point in
 let target:=endpoint pre d [survivor] [] oldPoint oldPoint pair root owner in
 let redo:=endpoint pre survivor [] [survivor] point point (invertStops pair) current index in
 step view (target::src) dst=
 Some (shown old (restoreSide pair) root owner oldPoint oldPoint,src,redo::dst) /\
 undoThenRedo view (target::src) dst=Some (view,dst,target::src).
Proof.
 intros d old now O P view target redo.
 assert (A:place pre d [survivor] post oldPoint=oldPoint) by (apply caret_replay;exact O).
 assert (B:place pre survivor [] post point=point) by (apply caret_replay;exact P).
 split.
 - pose proof (restore_step pre d [survivor] survivor [] post oldPoint oldPoint point point pair
                      root owner current index src dst) as F.
   cbn zeta in F. unfold installed in F. rewrite A in F. exact F.
 - pose proof (paired_round_trip pre d [survivor] survivor [] post oldPoint oldPoint point point pair
                      root owner current index src dst) as F.
   cbn zeta in F. unfold installed in F. rewrite A,B in F. exact F.
Qed.

(* The command stores the source width, not the width of a structural
   paragraph. Undo turns the restored text into escaped punctuation. *)
Theorem undo_markup start total :
 let stop:=start+length ruleText in stop<total ->
 marks true (stop-length ruleText) stop 0 total=[(start,stop)] /\
 let literal:=flat_map (Automatic.spell true) ruleText in
 Automatic.readLiteral literal=ruleText /\
 SourceBlocks.thematic literal=false /\ SourceBlocks.setext literal=0.
Proof.
 intros stop B. split;[|repeat split].
 assert (L:start<stop).
 { unfold stop. change (start<start+3). rewrite <-plus_n_Sm. apply le_n_S,plus_left. }
 unfold marks. apply le_bool in L,B. replace (stop-length ruleText) with start by (unfold stop;symmetry;apply cancel_end).
 unfold Nat.ltb. now rewrite L,B.
Qed.

(* A visible rule has exactly one native owner on a stable projected
   frame. In particular the overlay cannot introduce a second one. *)
Theorem stable_frame owner before middle last off dirty cursor a z rank :
 FrameLifetime.stillCurrent owner before=true -> a<=rank -> rank<z ->
 widthPercent=100 /\ MarkerPaint.count rank (flat_map
  (fun _=>PaintPassProgram.window true true a z)
  (MarkerPaint.dispatchFrame owner before middle last off dirty cursor))=1.
Proof.
 intros C L R. split;[reflexivity|]. rewrite MarkerPaint.projected_frame,C.
 apply le_bool in L,R. unfold Nat.ltb. now rewrite L,R.
Qed.

Theorem reread_rule read (pre raw post:Text) l r terminal :
 let old:=BreakProgram.breaks l++raw++BreakProgram.breaks r in
 let original:=pre++old++post in
 let new:=replacement true true terminal l r in
 let saved:=splice original (length pre) (length old) new in
 saved=pre++LF::LF::(BreakProgram.breaks (extra l+extra r)++post) /\
 SeamReparse.Reparsed read saved /\
 splice saved (length pre) (length new) old=original.
Proof.
 intros old original new saved.
 split.
 - unfold saved,original,new. rewrite write_exact,interior. reflexivity.
 - split;[apply SeamReparse.rebuilt|apply write_inverse].
Qed.
Print Assumptions delete_history.
Print Assumptions undo_markup.
Print Assumptions stable_frame.
Print Assumptions reread_rule.
