(* At a frame crossing the block argument is negative. The selection
   covers the whole document, regardless of the two saved row counts.
   The first header has an independent channel. Everything after it
   includes frame markers and object payloads as well as text. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Native NativeEdit Kernel Operations StringEditor
 Transfer Pieces AuthoringProgram StopReplay FragmentState FragmentProgram
 FragmentRange FragmentReplay TableState TableHistoryProgram FrameRoute.

Definition pack first more a p n m :=
 whole n m a p (paragraph first) (initial first) (middle first more).
Lemma head_tail t : firstn (length (t:Tape)) t=t.
Proof. induction t;[reflexivity|cbn;now rewrite IHt]. Qed.
Lemma capture_all h t a p n m :
 captureWhole (h::t) a p n m=Some (pack h t a p n m).
Proof.
 unfold captureWhole,pack,middle,fragmentCells.
 cbn [tape skipn length]. replace (S (length (map Ink (letters h)++tape t))-1) with (length (map Ink (letters h)++tape t)) by (symmetry;apply zero_sub). now rewrite zero_sub,head_tail.
Qed.
Lemma restore_all h t a p n m :
 restoreWhole (pack h t a p n m)=tape (h::t).
Proof.
 unfold restoreWhole,pack,middle. cbn [selected firstFormat firstFace tape].
 destruct (map Ink (letters h)++tape t);reflexivity.
Qed.
Theorem crossing_capture e pos removed added old more a p :
 let l:=oldSide e in let r:=newSide e in
 let '(x,y):=normalizeExtent l r (pos+removed) (pos+added) in
 (cellLast (atCell (lead l))<x \/ cellLast (atCell (lead r))<y \/
  grid (lead l)<>grid (lead r) \/ cellRow (atCell (lead l))<>cellRow (atCell (lead r)) \/
  cellColumn (atCell (lead l))<>cellColumn (atCell (lead r))) ->
 match recordScope e pos removed added with
 | InCell _ _ _=>False
 | AllFrames n m=>option_map restoreWhole (captureWhole (old::more) a p n m)=Some (tape (old::more))
 end.
Proof.
 pose proof (crossing_requires_document e pos removed added) as H.
 cbv zeta in H |- *. destruct (normalizeExtent _ _ _ _) as [lo hi].
 intro C. destruct (H C) as [n [m R]]. rewrite R,capture_all. cbn [option_map]. now rewrite restore_all.
Qed.

(* SessionCache must not replace a table or a formatted object with a
   QString of replacement characters. No lookup by image name or text. *)
Theorem preserve_frames empty hasList hasObject :
 keepResident empty false true hasList hasObject=true.
Proof. now destruct empty. Qed.
Theorem preserve_objects empty frames hasList :
 keepResident empty false frames hasList true=true.
Proof. now destruct empty,frames,hasList. Qed.

Record Command := command {
 fragment:Whole; sides:Stops; root:NativeRoot; originId:nat
}.
Definition make h t a p n m stops0 saved id :=
 command (pack h t a p n m) stops0 saved id.
Definition prepareWhole v entry0 :=
 match transferStop (FragmentReplay.stop v) (sides entry0) with
 | None=>None
 | Some (next,back)=>
   match inverseWhole (document v) (fragment entry0) (anchor v) (point v) with
   | None=>None
   | Some inverse=>Some ((entry0,next),command inverse back (source v) (origins v))
   end
 end.
Definition replayWhole v src dst :=
 match nativeTransfer false src dst (prepareWhole v) with
 | None=>None
 | Some ((entry0,next),remaining,moved)=>
   let data:=restoreWhole (fragment entry0) in
   match decode data with
   | None=>None
   | Some d=>let state:=fragment entry0 in
     let place:=fun i=>Nat.min i (length data-1) in
     Some (shown d next (root entry0) (originId entry0)
       (place (selectionStart state)) (place (selectionEnd state)),remaining,moved)
   end
 end.
Definition caret h t p := Nat.min p (length (tape (h::t))-1).
Definition project h t a p position version id :=
 shown (h::t) position version id (caret h t a) (caret h t p).

Theorem whole_step h t new rows_ a p x y n m pair savedId nowId old current src dst :
 let v:=shown (new::rows_) (requireSide pair) current nowId x y in
 let undo:=make h t a p n m pair old savedId in
 let redo:=make new rows_ x y m n (invertStops pair) current nowId in
 replayWhole v (undo::src) dst=
 Some (project h t a p (restoreSide pair) old savedId,src,redo::dst).
Proof.
 intros v undo redo. unfold replayWhole,nativeTransfer,prepareWhole,v,undo,make,transferStop.
 change (historyStep false false) with true.
 cbn [stop sides fragment document anchor point]. rewrite aligned.
 unfold inverseWhole. rewrite capture_all. cbn [fragment].
 rewrite restore_all,decode_exact. reflexivity.
Qed.

Definition wholeCycle v src dst :=
 match replayWhole v src dst with
 | None=>None
 | Some (before,rest,back)=>replayWhole before back rest
 end.
Theorem whole_roundtrip h t new rows_ a p x y n m pair savedId nowId old current src dst :
 let v:=shown (new::rows_) (requireSide pair) current nowId x y in
 let undo:=make h t a p n m pair old savedId in
 let i:=caret h t a in let j:=caret h t p in
 wholeCycle v (undo::src) dst=
 Some (project new rows_ x y (requireSide pair) current nowId,dst,
       make h t i j n m pair old savedId::src).
Proof.
 intros v undo i j. unfold wholeCycle,v,undo. rewrite whole_step.
 unfold project at 1. cbv zeta. change (restoreSide pair) with (requireSide (invertStops pair)).
 rewrite whole_step,flip_twice. reflexivity.
Qed.
Theorem wrong_projection v entry0 src dst :
 FragmentReplay.stop v<>requireSide (sides entry0) -> replayWhole v (entry0::src) dst=None.
Proof.
 intro D. unfold replayWhole,nativeTransfer,prepareWhole,transferStop.
 change (historyStep false false) with true. destruct (sameStop _ _) eqn:H;[apply same_position in H;contradiction|reflexivity].
Qed.

(* Equal U+FFFC and equal text faces cannot collapse distinct payloads.
   This also covers two instances of the same image with different
   metadata, and a formula whose cached picture happens to be identical. *)
Theorem payload_unique (a b:Payload) unitValue style bf cf left right tail :
 restoreWhole (pack (paragraphOf bf cf (left++glyph unitValue style a::right)) tail 0 0 0 0)=
 restoreWhole (pack (paragraphOf bf cf (left++glyph unitValue style b::right)) tail 0 0 0 0) ->
 a=b.
Proof.
 rewrite !restore_all. intro E. apply no_format_collapse in E.
 injection E as H. apply (f_equal (skipn (length left))) in H.
 rewrite !RefHistory.read_after in H. now injection H.
Qed.
Print Assumptions crossing_capture.
Print Assumptions preserve_objects.
Print Assumptions whole_step.
Print Assumptions whole_roundtrip.
Print Assumptions payload_unique.
