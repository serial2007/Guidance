(* The unit of dispatch is the native document or a projected leaf.
   A marker is part of the same line, regardless of its alphabet or
   the ascent of the object next to it. No second translated pass is
   available at the body painter. Qt owns positioning and rasterization. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering NativeEdit Rank Balance
 Selection Restriction SparseReplay Bridge Adjacent ScopeBoundaries PaintPassProgram.
Set Implicit Arguments.

Fixpoint count rank (ns:list nat) :=
 match ns with
 | []=>0
 | n::rest=>if Nat.eqb n rank then S (count rank rest) else count rank rest
 end.
Lemma earlier rank start n : rank<start -> count rank (visits start n)=0.
Proof.
 revert start. induction n;intros start L;[reflexivity|].
 cbn [count visits]. destruct (Nat.eqb start rank) eqn:E.
 - apply eqb_true in E. subst. exfalso. exact (no_cycle L).
 - apply IHn. now apply le_S.
Qed.
Lemma in_span n start rank :
 start<=rank -> rank<start+n -> count rank (visits start n)=1.
Proof.
 revert start. induction n;intros start A B.
 - rewrite <-plus_n_O in B. exfalso. exact (no_cycle (trans B A)).
 - cbn [visits count]. destruct (Nat.eqb start rank) eqn:E.
   + apply eqb_true in E. subst. now rewrite earlier by constructor.
   + apply IHn.
     * destruct (le_choice (S start) rank) as [L|L];[assumption|].
       destruct (Adjacent.before_or_at start rank) as [H|H];[exact H|].
       pose proof (both_way A H) as K. subst. rewrite self_equal in E. discriminate.
     * now rewrite <-plus_n_Sm in B.
Qed.
Lemma later rank start n : start+n<=rank -> count rank (visits start n)=0.
Proof.
 revert start. induction n;intros start L;[reflexivity|].
 cbn [count visits]. rewrite <-plus_n_Sm in L.
 destruct (Nat.eqb start rank) eqn:E.
 - apply eqb_true in E. subst. exfalso. exact (no_cycle (trans (le_n_S _ _ (plus_left rank n)) L)).
 - now apply IHn.
Qed.
Theorem visits_once valid current a z rank :
 count rank (window valid current a z)=
 if andb (andb valid current) (andb (Nat.leb a rank) (Nat.ltb rank z)) then 1 else 0.
Proof.
 destruct valid,current;try reflexivity. cbn [window andb].
 destruct (Nat.leb a rank) eqn:A.
 - apply le_bool in A. destruct (Nat.ltb rank z) eqn:Z.
   + apply le_bool in Z. apply in_span;[exact A|].
     assert (AZ:a<=z) by (eapply trans;[exact A|];eapply trans;[apply le_S,le_n|exact Z]).
     now rewrite count_gap.
   + apply less_true,le_bool in Z. apply later.
     destruct (le_choice a z) as [H|H];[now rewrite count_gap|].
     assert (D:z-a=0).
     { clear -H. revert z H. induction a;intros [|z] E;try reflexivity;
       [inversion E|apply IHa,le_S_n,E]. }
     now rewrite D,<-plus_n_O.
 - apply earlier. destruct (Adjacent.before_or_at rank a);[assumption|].
   apply le_bool in H. congruence.
Qed.

(* Each native callback can choose any list of glyphs and rectangles.
   The body compositor cannot crop the top of one glyph and translate
   it independently of the bottom or of an adjacent character. *)
Definition present {A} (layout:Pass->list A) calls := flat_map layout calls.
Theorem single_presentation {A} (layout:Pass->list A) dx box cursor :
 present layout (bodyPass dx box cursor)=layout (drawAt dx box cursor).
Proof. unfold present,bodyPass. cbn [flat_map]. apply ScopeBoundaries.append_nil. Qed.
Theorem leaf_presentation {A} (layout:Pass->list A) nonempty intersects dx band cursor :
 present layout (leaf nonempty intersects dx band cursor)=
 if andb nonempty intersects then layout (drawAt dx band cursor) else [].
Proof. destruct nonempty,intersects;try reflexivity. apply single_presentation. Qed.
Print Assumptions visits_once.
Print Assumptions single_presentation.
Print Assumptions leaf_presentation.

Require Import FrameProgram FrameLifetime.
(* Re-entrant painting may issue a new update. The old frame is never
   painted a second time to complete the gutter. Its overlay and its
   request for a future paint are separate actions. *)
Definition dispatchPhase off dirty cursor phase :=
 match phase with
 | FrameProgram.Body=>bodyPass off dirty cursor
 | Overlay | Refresh=>[] end.
Definition dispatchFrame owner before middle last off dirty cursor :=
 flat_map (dispatchPhase off dirty cursor) (inspected owner before middle last).

Theorem frame_dispatch owner before middle last off dirty cursor :
 dispatchFrame owner before middle last off dirty cursor=
 if stillCurrent owner before then [drawAt off dirty cursor] else [].
Proof.
 unfold dispatchFrame,inspected,paint.
 now destruct (stillCurrent owner before),(stillCurrent owner middle),(stillCurrent owner last).
Qed.

Theorem completed_frame {A} (native:PaintPassProgram.Pass->list A) owner before middle last off dirty cursor :
 inspected owner before middle last=(FrameProgram.Body::Overlay::[]) ->
 matches owner before /\ matches owner middle /\ matches owner last /\
 present native (dispatchFrame owner before middle last off dirty cursor)=
   native (drawAt off dirty cursor).
Proof.
 intro H. destruct (proj1 (normal_order _ _ _ _) H) as [B [M L]].
 split;[assumption|]. split;[assumption|]. split;[assumption|].
 rewrite frame_dispatch,(proj2 (checked_identity _ _) B).
 apply single_presentation.
Qed.
Theorem projected_frame owner before middle last off dirty cursor layout flow a z rank :
 let phases:=dispatchFrame owner before middle last off dirty cursor in
 count rank (flat_map (fun _=>window layout flow a z) phases)=
 if stillCurrent owner before then
   if andb (andb layout flow) (andb (Nat.leb a rank) (Nat.ltb rank z)) then 1 else 0
 else 0.
Proof.
 rewrite frame_dispatch. destruct (stillCurrent owner before);[|reflexivity].
 cbn [flat_map]. rewrite ScopeBoundaries.append_nil. apply visits_once.
Qed.
Print Assumptions completed_frame.
Print Assumptions projected_frame.

Require Import Rendering StringEditor LocalRows FencedCommand EditSpecification
 LiveEdit EditClosure SourceDisplay RenderModel.
(* The same published frame after an arbitrary sequence of model edits
   is handed to the single native pass and to the independent reopen.
   Nothing assumes equal pixels from two different layouts. *)
Theorem reopened_presentation {A} (paint:SourceDisplay.Frame->PaintPassProgram.Pass->list A)
    s events cuts cfg limit owner before middle last off dirty cursor :
 let live:=performAll limit (openFile cfg s) events in
 let disk:=readString (pieces cuts (units (source (store live)))) in
 let '(finalCfg,wanted):=requireAll limit cfg (beginDocument s) events in
 inspected owner before middle last=(FrameProgram.Body::Overlay::[]) ->
 disk=source wanted /\
 present (paint (shown (pixelsIn live))) (dispatchFrame owner before middle last off dirty cursor)=
 paint (reopen finalCfg disk) (drawAt off dirty cursor).
Proof.
 pose proof (local_equals_reopened s events cuts cfg limit) as H.
 cbn zeta in H |- *. destruct (requireAll _ _ _ _) as [lastCfg expected].
 intros Done. destruct H as [_ [_ [D [_ [_ [_ [_ [R _]]]]]]]].
 split;[exact D|]. rewrite R.
 exact (proj2 (proj2 (proj2 (@completed_frame A _ owner before middle last off dirty cursor Done)))).
Qed.
Print Assumptions reopened_presentation.

(* Rows are the ordered visible rows after the visibility and clip
   checks. A box names its geometry and block brush, never a glyph run.
   PreviousRow equals the last visible index precisely when the last
   row recorded a code background (visible indices strictly increase). *)
Record BackRow := backRow {
 verbatimRow:bool; hasPaper:bool; fixedPitch:bool;
 previousCode:bool; previousPaper:bool; validJoin:bool;
 inkBox:nat; joinBox:nat }.
Definition recordedRow r := PaintPassProgram.eligible (verbatimRow r) (hasPaper r).
Definition rowBands r := bands (verbatimRow r) (hasPaper r) (fixedPitch r)
 (previousCode r) (previousPaper r) (validJoin r) (inkBox r) (joinBox r).
Fixpoint underlay rows recorded empty lastRecorded sameNext nextBrush extends tail :=
 match rows with
 | []=>footer recorded empty lastRecorded sameNext nextBrush extends tail
 | r::rest=>rowBands r++underlay rest (orb recorded (recordedRow r)) false
    (recordedRow r) sameNext nextBrush extends tail
 end.
Definition noCode rows := fold_right (fun r ok=>andb (negb (verbatimRow r)) ok) true rows.
Lemma no_bands rows next paper valid tail : noCode rows=true ->
 forall empty,underlay rows false empty false next paper valid tail=[].
Proof.
 induction rows as [|r rs IH];intros H empty;[reflexivity|].
 change (andb (negb (verbatimRow r)) (noCode rs)=true) in H.
 cbn [underlay]. unfold rowBands,recordedRow.
 destruct (verbatimRow r);[discriminate|]. exact (IH H false).
Qed.

(* The underlay changes no background in an all-prose frame, even if
   the code footer and every damage/geometry observation are arbitrary. *)
Theorem native_background {A} (native:PaintPassProgram.Pass->list A)
    (fill:nat->A) (damaged:nat->bool) rows next paper valid tail
    owner before middle last off dirty cursor :
 noCode rows=true ->
 inspected owner before middle last=(FrameProgram.Body::Overlay::[]) ->
 map fill (flat_map (fun box=>fillBand (damaged box) box)
     (underlay rows false true false next paper valid tail))++
 present native (dispatchFrame owner before middle last off dirty cursor)=
 native (drawAt off dirty cursor).
Proof.
 intros Prose Done. rewrite no_bands by assumption.
 exact (proj2 (proj2 (proj2 (@completed_frame A native owner before middle last off dirty cursor Done)))).
Qed.
Print Assumptions native_background.

(* A prose row in a mixed frame neither submits a box nor becomes a
   pending continuation. Other rows still retain their original joins. *)
Theorem mixed_row r rest recorded empty wasLast next paper valid tail :
 verbatimRow r=false ->
 underlay (r::rest) recorded empty wasLast next paper valid tail =
 underlay rest recorded false false next paper valid tail.
Proof.
 intro P. cbn [underlay]. unfold rowBands,recordedRow.
 rewrite P. now destruct recorded.
Qed.

Theorem reopened_background {A} (paint:SourceDisplay.Frame->PaintPassProgram.Pass->list A)
    (fill:nat->A) (damaged:nat->bool) rows next paper valid tail
    s events cuts cfg limit owner before middle last off dirty cursor :
 let live:=performAll limit (openFile cfg s) events in
 let disk:=readString (pieces cuts (units (source (store live)))) in
 let '(finalCfg,wanted):=requireAll limit cfg (beginDocument s) events in
 noCode rows=true ->
 inspected owner before middle last=(FrameProgram.Body::Overlay::[]) ->
 disk=source wanted /\
 map fill (flat_map (fun box=>fillBand (damaged box) box)
     (underlay rows false true false next paper valid tail))++
 present (paint (shown (pixelsIn live))) (dispatchFrame owner before middle last off dirty cursor)=
 paint (reopen finalCfg disk) (drawAt off dirty cursor).
Proof.
 pose proof (@reopened_presentation A paint s events cuts cfg limit owner before middle last off dirty cursor) as H.
 cbn zeta in H |- *. destruct (requireAll _ _ _ _) as [lastCfg expected].
 intros Q Done. rewrite no_bands by assumption. apply H,Done.
Qed.
Print Assumptions mixed_row.
Print Assumptions reopened_background.
