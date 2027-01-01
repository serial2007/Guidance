(* A paste has exactly one source call. The stored string, displayed
   spelling, branch of history and all subsequent operations are related
   to this call, never to independently proposed endpoints. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Selection Restriction Damage ScopeBoundaries NativeEntries UnifiedEdit SourceCall
 RenderModel LocalRows LiveEdit EditSpecification EditClosure ClipboardTransferProgram.
Require Native DirectUpdate SourceDisplay PublicTransfer ClipboardIngress PasteInput.

Definition command reverse a := Input (sliceRequest reverse a).
Definition paste limit cfg m reverse a:=receive limit m (cfg,command reverse a).
Theorem one_input limit cfg m reverse a :
 let next:=paste limit cfg m reverse a in
 store next=sliceDocument limit (store m) a /\
 window next=store next /\
 pixelsIn next=freshView cfg (source (store next)).
Proof.
 intro next. split;[|split;[apply previous_exact|apply step_frame]].
 unfold next,paste,command. rewrite step_store. symmetry. apply slice_request.
Qed.

Theorem every_prefix limit initial events :
 let live:=performAll limit initial events in
 window live=store live /\
 (parameters (pixelsIn live),store live)=
    requireAll limit (parameters (pixelsIn initial)) (store initial) events /\
 (forall cuts,
   let disk:=readString (pieces cuts (units (source (store live)))) in
   disk=source (store live) /\
   RenderModel.shown (pixelsIn live)=SourceDisplay.reopen (parameters (pixelsIn live)) disk).
Proof.
 intro live. split;[apply previous_exact|]. split;[apply synchronized|].
 intro cuts. unfold readString. rewrite read_pieces,exact_string. split;[reflexivity|].
 rewrite (attached live) at 1. reflexivity.
Qed.

Definition siteCall self left selected (v:string):=
 sourceSlice self (StringEditor.size left) (StringEditor.size left+StringEditor.size selected) (Some v) None.
Definition editAt limit cfg m reverse self l old v:=
 paste limit cfg m reverse (siteCall self l old v).
Theorem linked_history limit cfg m reverse self l old r v cuts events :
 let d:=store m in let value:=concatenate l (concatenate v r) in
 source d=concatenate l (concatenate old r) ->
 StringEditor.size (source d)<=limit -> StringEditor.size value<=limit ->
 Native.seam (units (source d)) (StringEditor.size l)=true ->
 Native.seam (units (source d)) (StringEditor.size l+StringEditor.size old)=true ->
 let call:=siteCall self l old v in
 let live:=editAt limit cfg m reverse self l old v in
 let back:=receive limit live (cfg,Input StepBack) in
 let forth:=receive limit back (cfg,Input StepForward) in
 let continued:=performAll limit live events in
 submitSlice limit d call=Some (units value) /\
 source (store live)=value /\
 bytes (source (store live))=bytes l++bytes v++bytes r /\
 window live=store live /\
 readString (pieces cuts (units (source (store live))))=value /\
 RenderModel.shown (pixelsIn live)=SourceDisplay.reopen cfg value /\
 undoStack (store live)=currentEnd d::undoStack d /\ redoStack (store live)=[] /\
 currentEnd (store back)=currentEnd d /\
 forth=live /\
 window continued=store continued /\
 (parameters (pixelsIn continued),store continued)=requireAll limit cfg (store live) events.
Proof.
 intros d value E L R A Z call live back forth continued.
 destruct (@SourceCall.slice_complete limit d self l old r (Some v) None E L R A Z)
   as [G [S [B [_ [_ [U [V [_ [_ [K F]]]]]]]]]].
 pose proof (one_input limit cfg m reverse call) as [D [W P]].
 change (store live=sliceDocument limit d call) in D.
 change (window live=store live) in W.
 change (pixelsIn live=freshView cfg (source (store live))) in P.
 assert (T:source (store live)=value) by (rewrite D;exact S).
 assert (Q:store back=send limit (store live) StepBack) by (unfold back;apply step_store).
 assert (Y:store forth=store live).
 { unfold forth. rewrite step_store,Q,D. cbn [intent]. rewrite !DirectUpdate.implemented_request in F. exact F. }
 split;[exact G|]. split;[exact T|]. split;[rewrite D;exact B|].
 split;[exact W|]. split;[unfold readString;now rewrite read_pieces,exact_string|].
 split;[rewrite P,T;reflexivity|]. split;[rewrite D;exact U|]. split;[rewrite D;exact V|].
 split;[rewrite Q,D;rewrite DirectUpdate.implemented_request in K;exact K|].
 split;[apply exact_state;unfold forth at 2;rewrite step_frame;fold forth;now rewrite Y,P|].
 split;[apply previous_exact|]. exact (synchronized limit events live).
Qed.

(* Prefix/suffix padding is attached to the payload, never to the grant.
   The partner of a previously incomplete delimiter may enlarge the read
   window, without overwriting that partner. *)
Definition wire (leading trailing:Text) left headProse headEmpty right tailProse tailEmpty input:=
 leading++pad left headProse headEmpty++input++pad right tailProse tailEmpty++trailing.
Theorem granted limit l old r pre post left a b right x y input :
 let v:=wire pre post left a b right x y input in
 let oldText:=l++old++r in let next:=l++v++r in
 length oldText<=limit ->length next<=limit ->
 Native.seam oldText (length l)=true ->Native.seam oldText (length l+length old)=true ->
 CommandProgram.publishPayload limit oldText (length l) (length l+length old) v=Some next /\
 selected next (length (l++pre++pad left a b)) (length input)=input.
Proof.
 intros v oldText next L R A Z. split;[apply Commands.full_intent;assumption|].
 unfold next,v,wire. rewrite <-!app_assoc.
 rewrite (app_assoc l pre (pad left a b++input++pad right x y++post++r)).
 rewrite (app_assoc (l++pre) (pad left a b) (input++pad right x y++post++r)).
 rewrite (app_assoc l pre (pad left a b)). apply copy_exact.
Qed.
Print Assumptions linked_history.
Print Assumptions every_prefix.
