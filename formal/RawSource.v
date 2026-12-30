(* Separate the guarantees that follow from a string alone from the
   downstream consistency law for one fixed event producer. No argument
   to the fence reference reader supplies tags, cells, E flags, or pairs. *)
From Corelib Require Import Lists.ListDef Init.Byte.
Require Import EditRender Rendering StringEditor DirectUpdate ContainerProgram
  ContainerRepairProgram ContainerRepair ScopeNative ScopeBoundaries UnifiedDisplay.

(* Reference parse: at every opener visit the actual remaining rows
   under their container prefixes. Do not use the suffix maximum or the
   editor's decision about whether a closing delimiter exists. *)
Fixpoint referenceRows ctx (xs:list Text) :=
 match xs with
 | []=>[]
 | x::tail=>
    let atRow:=ContainerProgram.scan ctx x in
    let out:=next atRow in
    match kind atRow with
    | Open=>
        let closes:=match active out with
          | Some m=>paired (parents out) m tail
          | None=>false end in
        if closes then row x Opening::referenceRows out tail
        else row x ErrorRow::referenceRows beginScope tail
    | Close=>row x Closing::referenceRows out tail
    | Payload=>row x Code::referenceRows out tail
    | Prose=>row x Body::referenceRows out tail
    end
 end.

Theorem raw_roles spaces xs : forall ctx,
 decideRows spaces ctx xs=referenceRows ctx xs.
Proof.
 induction xs as [|x tail IH];intro ctx;[reflexivity|].
 cbn [decideRows referenceRows].
 destruct (kind (ContainerProgram.scan ctx x)) eqn:K;
   try (rewrite IH;reflexivity).
 destruct (open_active ctx x K) as [levels [m [pad H]]].
 rewrite H,no_false_negative. cbn [active parents].
 destruct (paired levels m tail);now rewrite IH.
Qed.

Definition fromString (s:string) := referenceRows beginScope (physical (units s)).
Theorem fence_string_exact s : emit (fromString s)=units s.
Proof.
 unfold fromString,emit. rewrite <-(raw_roles ContainerProgram.horizontal),fence_cover.
 unfold physical. pose proof (every_unit_covered (units s)) as H.
 destruct (split (units s));exact H.
Qed.

(* Compute the structural layer after each real request, including undo,
   redo and arbitrary replacement strings. Its cache starts with the
   implementation keys and is updated in order. The independent reader
   receives only the resulting file. *)
Definition fenceKeys c roles := Rendering.layout c roles 0 1.
Definition structuralFrame c roles := EditRender.fresh paintRow c (fenceKeys c roles).
Definition classified spaces d := decideRows spaces beginScope (physical (inputUnits d)).
Fixpoint dispatchRows spaces c limit d cache (commands:list Request) :=
 match commands with
 | []=>(d,cache)
 | command::rest=>
    let changed:=invoke limit d command in
    let keys:=fenceKeys c (classified spaces changed) in
    dispatchRows spaces c limit changed (update paintRow keyEq c keys cache) rest
 end.
Lemma structural_refinement spaces c limit commands : forall d,
 let target:=EditRender.run (send limit) d commands in
 dispatchRows spaces c limit d (structuralFrame c (classified spaces d)) commands=
 (target,structuralFrame c (fromString (source target))).
Proof.
 induction commands as [|command rest IH];intro d.
 - cbn [dispatchRows EditRender.run]. unfold classified,inputUnits.
   now rewrite raw_roles.
 - cbn [dispatchRows EditRender.run]. rewrite implemented_request.
   unfold structuralFrame at 1. rewrite local_equals_fresh. apply IH.
Qed.

Theorem raw_fence_reopen c limit (s:string) commands cuts :
 let d:=beginDocument s in
 let live:=dispatchRows ContainerProgram.horizontal c limit d
     (structuralFrame c (classified ContainerProgram.horizontal d)) commands in
 let saved:=pieces cuts (inputUnits (fst live)) in
 let reopened:=readString saved in
 fst live=EditRender.run (send limit) d commands /\
 reopened=source (fst live) /\
 emit (fromString reopened)=inputUnits (fst live) /\
 snd live=structuralFrame c (fromString reopened).
Proof.
 intros d live saved reopened.
 assert (R:reopened=source (fst live)).
 { unfold reopened,readString,saved,inputUnits. rewrite read_pieces. apply exact_string. }
 rewrite R, fence_string_exact. unfold live. rewrite structural_refinement.
 repeat split.
Qed.

(* The bound remains sound even if the Unicode space classifier differs
   between calls. No user-provided pairing bit appears on either side. *)
Theorem arbitrary_space_classifiers a b s :
 decideRows a beginScope (physical (units s))=decideRows b beginScope (physical (units s)).
Proof. now rewrite !raw_roles. Qed.

(* Full layer data may be arbitrary and different on each call. Do not
   assume determinism for this part. The input is recovered from each
   screen's owned ranges, not from the source stored in the editor. *)
Fixpoint drive limit c spaces d screen_ (steps:list (Request*list TraceRow)) :=
 match steps with
 | []=>(d,screen_)
 | (e,tape)::tail=>
     let d':=invoke limit d e in
     drive limit c spaces d' (repaint spaces c (inputUnits d') tape screen_) tail
 end.
Lemma raw_invariant limit c spaces steps : forall d v,
 reconstruct (blocksAtSource v)=inputUnits d ->
 let live:=drive limit c spaces d v steps in
 fst live=EditRender.run (send limit) d (map fst steps) /\
 reconstruct (blocksAtSource (snd live))=inputUnits (fst live).
Proof.
 induction steps as [|[e tape] tail IH];intros d v H;[now split|].
 cbn [map fst drive EditRender.run]. rewrite implemented_request.
 apply IH. apply exact_source.
Qed.
Theorem independent_reconstruction limit c a b (s:string) initial steps freshEvents cuts :
 let d:=beginDocument s in
 let live:=drive limit c a d (openScreen a c (units s) initial) steps in
 let spec:=EditRender.run (send limit) d (map fst steps) in
 let reopened:=readString (pieces cuts (inputUnits (fst live))) in
 let disk:=openScreen b c (units reopened) freshEvents in
 fst live=spec /\ reopened=source spec /\
 reconstruct (blocksAtSource (snd live))=units reopened /\
 reconstruct (blocksAtSource disk)=units reopened.
Proof.
 intros d live spec reopened disk.
 assert (H:fst live=spec /\ reconstruct (blocksAtSource (snd live))=inputUnits (fst live)).
 { unfold live,spec. apply raw_invariant. apply exact_source. }
 destruct H as [L R].
 assert (E:reopened=source (fst live)).
 { unfold reopened,readString,inputUnits. rewrite read_pieces. apply exact_string. }
 split;[exact L|]. split;[now rewrite E,L|].
 split;[now rewrite E|apply exact_source].
Qed.
Print Assumptions raw_fence_reopen.
Print Assumptions independent_reconstruction.

(* Arbitrary, history-dependent misclassification before the last call
   cannot survive by cache reuse. No member of the input sequence supplies
   an expected classification. The final tape is made explicit so that
   the exact remaining obligation is visible. *)
Fixpoint lastEvents (prior:list TraceRow) (steps:list (Request*list TraceRow)) :=
 match steps with
 | [] => prior
 | (_,events)::tail => lastEvents events tail
 end.
Lemma final_projection limit c spaces steps : forall d initial,
 let result:=drive limit c spaces d (openScreen spaces c (inputUnits d) initial) steps in
 snd result=openScreen spaces c (inputUnits (fst result)) (lastEvents initial steps).
Proof.
 induction steps as [|[e events] tail IH];intros d initial;[reflexivity|].
 cbn [drive lastEvents]. rewrite update_from_live. apply IH.
Qed.

Theorem all_layers_last_call limit c spaces (s:string) initial steps cuts :
 let live:=drive limit c spaces (beginDocument s) (openScreen spaces c (units s) initial) steps in
 let reopened:=readString (pieces cuts (inputUnits (fst live))) in
 snd live=openScreen spaces c (units reopened) (lastEvents initial steps).
Proof.
 intros live reopened.
 assert (H:reopened=source (fst live)).
 { unfold reopened,readString,inputUnits. rewrite read_pieces. apply exact_string. }
 rewrite H. exact (final_projection limit c spaces steps (beginDocument s) initial).
Qed.

(* The consistency law cannot establish completeness of a scanner.
   Two deterministic functions on the same one-character source are
   both allowed by display_equals_reopen. One loses its diagnostic. *)
Definition dollar := String (word16 x24 x00) EmptyString.
Lemma dollar_units : units dollar = [36].
Proof. reflexivity. Qed.
Definition noEvents (_:Text) : list TraceRow := [].
Definition literalRow (s:Text) : list TraceRow :=
 [observations [] [fact (Literal s) 0]].
Theorem diagnostics_depend_on_scanner c :
 let screenA:=fromDisk noEvents ContainerProgram.horizontal c dollar in
 let screenB:=fromDisk literalRow ContainerProgram.horizontal c dollar in
 masks (classifications screenA)=[false] /\
 masks (classifications screenB)=[true] /\
 screenA<>screenB.
Proof.
 intros a b.
 assert (A:masks (classifications a)=[false]).
 { unfold a,b,fromDisk. rewrite dollar_units. reflexivity. }
 assert (B:masks (classifications b)=[true]).
 { unfold a,b,fromDisk. rewrite dollar_units. reflexivity. }
 split;[exact A|]. split;[exact B|].
 intro H. rewrite H,B in A. discriminate.
Qed.
Print Assumptions all_layers_last_call.
Print Assumptions diagnostics_depend_on_scanner.
