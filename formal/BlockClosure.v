(* From the old source and structural command to its live frame, serialized
   UTF-16 units and both history directions. The site is computed before
   painting; no new spelling, successful receipt or target frame is supplied. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering Kernel StringEditor Native NativeEdit
  FenceProgram FenceLexer FenceWriter FencedCommand CommandProgram Commands
  DirectUpdate LiveEdit LocalRows EditSpecification EditClosure SourceDisplay RenderModel
  Rank Balance SourceRows.
Require MarkupProgram.

Lemma feeds_encodable n : encodable (copies n LF).
Proof.
 induction n;[reflexivity|].
 change (encodable ([LF]++copies n LF)).
 apply joined_bytes;[reflexivity|assumption].
Qed.
Lemma wire_encodable n left right frame marker language wave :
 encodable (blankWire n left right frame (units marker) (units language) wave).
Proof.
 unfold blankWire. apply joined_bytes;[|apply feeds_encodable].
 apply joined_bytes.
 - apply joined_bytes;[apply feeds_encodable|].
   destruct frame;[|reflexivity]. apply joined_bytes;[unfold encodable;now rewrite exact_string|reflexivity].
 - exact (block_units EmptyString language wave).
Qed.

Definition fromBlank low n left right frame marker language wave :=
 let p:=low+MarkupProgram.gapPrefix frame left n in
 let value:=blankWire n left right frame (units marker) (units language) wave in
 Input (Write (choose false p p) (asString value)).

Theorem command_frame (s marker language:string) low n left right frame wave c limit cuts :
 let point:=low+Nat.min (if frame:bool then 1 else left) n in
 let expected:=blankIntent frame left right n (units marker) (units language) wave in
 let next:=firstn point (units s)++expected++skipn point (units s) in
 let op:=fromBlank low n left right frame marker language wave in
 let live:=receive limit (openFile c s) (c,op) in
 let back:=receive limit live (c,Input StepBack) in
 let forth:=receive limit back (c,Input StepForward) in
 low+n<=StringEditor.size s -> StringEditor.size s<=limit -> StringEditor.size s+length expected<=limit ->
 Native.seam (units s) point=true ->
 blankCall limit (units s) low n left right frame (units marker) (units language) wave=Some next /\
 units (source (store live))=next /\
 readString (pieces cuts (units (source (store live))))=asString next /\
 RenderModel.shown (pixelsIn live)=reopen c (asString next) /\
 source (store back)=s /\
 RenderModel.shown (pixelsIn back)=reopen c s /\ forth=live.
Proof.
 intros p v next op live back forth E L A B.
 pose proof (@blank_dispatch limit (units s) low n left right frame (units marker)
              (units language) wave E L A B) as [_ [_ [I _]]].
 split;[exact I|].
 assert (V:encodable v).
 { unfold v. rewrite <-blank_wire_exact. apply wire_encodable. }
 assert (P:p<=StringEditor.size s).
 { unfold p. rewrite <-prefix_exact.
   eapply Rank.trans; [apply Rank.plus_both;[apply le_n|apply prefix_bounded]|exact E]. }
 assert (H:intent limit (beginDocument s) op=
           replace (beginDocument s) (asString next) (p+length v)).
 { unfold op,fromBlank. rewrite prefix_exact,blank_wire_exact. fold p v.
   cbn [intent send]. unfold change,bounds.
   change (source (beginDocument s)) with s.
   cbn [choose anchor focus]. unfold upperEdge,lowerEdge.
   rewrite leb_refl,(proj1 (le_bool _ _) P).
   assert (Z:p-p=0) by (clear;induction p;auto).
   rewrite Z. unfold writable,spliceable,endpoints,spliceString.
   assert (S:StringEditor.size (asString v)=length v) by (unfold StringEditor.size;now rewrite V).
   rewrite S,(proj1 (le_bool _ _) L),(proj1 (le_bool _ _) P).
   replace (StringEditor.size s-0) with (StringEditor.size s) by (destruct (StringEditor.size s);reflexivity).
   rewrite (proj1 (le_bool _ _) L), (suffix_fits _ _ _ (proj1 (le_bool _ _) A)),<-plus_n_O,B.
   unfold splice. rewrite V,<-plus_n_O. reflexivity. }
 assert (T:units (asString next)=next).
 { pose proof (valid_splice s p 0 (asString v)) as F.
   unfold spliceString,splice in F. now rewrite V,<-plus_n_O in F. }
 assert (State:forth=live).
 { apply exact_state. unfold forth,back,live. rewrite !step_frame,!step_store.
   change (store (openFile c s)) with (beginDocument s). rewrite H.
   cbn [intent send beginDocument replace currentEnd undoStack redoStack composition
       clip source textOf store pixelsIn RenderModel.shown freshView]. reflexivity. }
 rewrite State.
 unfold forth,back,live. rewrite !step_frame,!step_store.
 change (store (openFile c s)) with (beginDocument s). rewrite H.
 cbn [intent send beginDocument replace currentEnd undoStack redoStack composition
      clip source textOf store pixelsIn RenderModel.shown freshView].
 unfold readString. rewrite read_pieces,exact_string. repeat split;assumption.
Qed.
Print Assumptions command_frame.
