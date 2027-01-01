(* Observer and publisher read the same weak ownership group. A valid
   selection alone does not authorize a paste on a different version. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering NativeEdit Rank Balance Damage
 StringEditor Kernel ClockProgram Lifetime.
Require PasteInput LiveEdit ClipboardCommit.
Definition onVersion (issued live:Ticket) :=
 ClockProgram.observation (ownerMatch issued live) (snd issued) (snd live).
Lemma same_version t u:onVersion t u=true <->t=u.
Proof.
 unfold onVersion,ClockProgram.observation,ownerMatch,publishable.
 destruct t as [x i],u as [y j]. cbn [andb fst snd].
 split.
 - intro H. apply andb_iff in H as [X Y]. apply eqb_true in X,Y. now subst.
 - intro H. injection H as -> ->. now rewrite !self_equal.
Qed.
Definition permitted captured notices target ticket live :=
 andb (PasteInput.current captured notices target) (onVersion ticket live).
Theorem no_retarget ceiling issued n captured notices target :
 legal ceiling issued ->
 permitted captured notices target issued (publications ceiling n issued)=true <->
 PasteInput.liveSince notices=true /\ PasteInput.atDestination captured target /\ n=0.
Proof.
 intro L. unfold permitted. rewrite andb_iff,PasteInput.target_iff,same_version,
    (proj2 (no_revival n L)). tauto.
Qed.
Record Control:=control { editor:nat; visible:bool; canEdit:bool }.
Definition destination m view :=
 PasteInput.destination (editor view) (visible view) (canEdit view) (LiveEdit.store m).
Definition deliver limit cfg m reverse a captured notices view issued live :=
 if permitted captured notices (destination m view) issued live
 then ClipboardCommit.paste limit cfg m reverse a else m.
Theorem stale limit cfg m reverse a ceiling issued n captured notices target :
 legal ceiling issued ->n<>0 ->
 deliver limit cfg m reverse a captured notices target issued (publications ceiling n issued)=m.
Proof.
 intros L E. unfold deliver. destruct (permitted _ _ _ _ _) eqn:H;[|reflexivity].
 apply no_retarget in H;[tauto|exact L].
Qed.
Theorem admitted limit cfg m reverse a captured notices target issued live :
 permitted captured notices (destination m target) issued live=true ->
 let next:=deliver limit cfg m reverse a captured notices target issued live in
 issued=live /\ PasteInput.atDestination captured (destination m target) /\
 focused (LiveEdit.store m)=focused (PasteInput.state captured) /\
 LiveEdit.store next=SourceCall.sliceDocument limit (LiveEdit.store m) a /\
 LiveEdit.window next=LiveEdit.store next /\
 LiveEdit.pixelsIn next=RenderModel.freshView cfg (source (LiveEdit.store next)).
Proof.
 intro H. unfold deliver. rewrite H. unfold permitted in H.
 apply andb_iff in H as [X Y]. apply same_version in Y. apply PasteInput.target_iff in X.
 split;[exact Y|]. split;[exact (proj2 X)|]. split;[|apply ClipboardCommit.one_input].
 destruct X as [_ [_ [_ [_ [A B]]]]]. unfold focused. rewrite A,B. reflexivity.
Qed.
Print Assumptions no_retarget.
Print Assumptions stale.
Print Assumptions admitted.
