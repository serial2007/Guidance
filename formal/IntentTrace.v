(* The post-edit display and the stored spelling can agree on the same
   unintended change. Issue a program over typed positions before the
   action. Its only document input is the accepted previous version.
   The joint result is evidence for review, never a save veto. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Native NativeEdit Rendering StringEditor Rank
 Balance Selection Restriction Damage ScopeBoundaries OwnerVersions
 HistoryPublication SessionHistory ObservedSession.
Require OwnerRead IntentTransfer IntentTape NativeEntries UnifiedEdit SemanticProjection AuthorityTrace
 RootCoherence OwnerSurface OwnerView Lifetime DirectPaste OwnerPublication
 SourceMarkup SelectionTrack SelectionTrackProgram.

Require Import InputIntent.
Require NumberedSurface PasteIntent ReopenIntent.

(* Deferred scroll cannot change the deletion's semantic grant. *)

Definition atBreak w doc revision i backward deferred:Operation:=
 let start:=if backward:bool then i+1 else i in
 let stop:=if backward then i else i+1 in
 DeleteRange (w,(UnifiedEdit.cursor doc revision (Offset start) (Offset stop) false,(deferred,tt))).
Theorem separator_call w doc revision backward deferred root prefix r suffix grids actual:
 let old:=IntentTape.sheet (root::prefix++IntentTape.Start r::suffix) grids in
 let request:=atBreak w doc revision (length prefix) backward deferred in
 IntentTape.agrees (issue old request) actual=true <->
 actual=IntentTape.sheet (root::prefix++suffix) grids.
Proof. exact (IntentTape.boundary_only root prefix r suffix grids backward actual). Qed.
Theorem no_reclassification w doc revision backward deferred root prefix r before old tail f c
  grids actual next rest :
 SemanticProgram.code old<>SemanticProgram.code next ->
 let initial:=IntentTape.sheet
   (root::prefix++IntentTape.Start r::before++IntentTape.Glyph (IntentTape.stable old) c f::tail) grids in
 let command:=atBreak w doc revision (length prefix) backward deferred in
 skipn (S (length prefix+length before)) (IntentTape.tape actual)=
      IntentTape.Glyph (IntentTape.stable next) c f::rest ->
 IntentTape.agrees (issue initial command) actual=false.
Proof. exact (IntentTape.changed_owner root prefix r before old tail f c grids backward actual next rest). Qed.

(* Geometry is measured on the surviving version. For a deferred
   erase the reveal callback sees that very sheet, its measured height
   and the held tracks. A stale layout cannot authorize this callback. *)
Module Track:=SelectionTrackProgram.
Definition revealJoined actual prior stable limits start attempt first past height fallback
 (measure:IntentTape.Sheet->nat) (reveal:IntentTape.Sheet->nat->Track.Track->Track.Track):=
 let target:=Track.targetY false false true true first past past height (measure actual) fallback in
 Track.lineEdit true false prior stable limits start attempt (reveal actual target).
Definition joinedFrame deferred actual result:=
 deferred=true -> forall prior stable limits start attempt first past height fallback measure reveal,
 SelectionTrack.fits start limits ->
 let step:=measure result in
 let shown:=revealJoined actual prior stable limits start attempt first past height fallback measure reveal in
 shown=(if Track.prepare false true false true stable
       then reveal result (height-step) start else start) /\
 (Track.projected stable=true -> Track.publishing stable=true \/ Track.pendingEdit stable=true ->
    shown=start) /\
 (step<=height ->Track.targetY false false true true first past past height (measure actual) fallback+step=height).
Lemma final_geometry deferred actual result:actual=result ->joinedFrame deferred actual result.
Proof.
 intros -> _ prior stable limits start attempt first past height fallback measure reveal F step shown.
 destruct (SelectionTrack.adjacent_bottom first past height (measure result) fallback) as [A [B _]].
 unfold shown,revealJoined. split.
 - rewrite SelectionTrack.settled_line by exact F. now rewrite A.
 - split;[intros P Q;now apply SelectionTrack.stale_line|exact B].
Qed.

Inductive Fault:=Surface (at_:nat) | Effect (at_:nat) | Outside (at_:nat).
Section Trace.
Variable p limit cap ceiling:nat.
Variable refs:SourceMarkup.Attributes.
Variable themeOf:bool->OwnerSurface.Theme.
Let read:=OwnerSurface.reader refs themeOf.
Variable survey:nat->Observation.
Let decoder:=AuthorityTrace.opened p read.
Definition observed n s:=IntentTape.image (mode (survey n)) (seen p survey n s).
Definition reopened n s:=IntentTape.image (mode (survey n)) (decoder (mode (survey n)) (raw (doc s))).
(* Presentation is a projection of the previous raw version under the
   new view settings. History targets are read from the old stack. No
   command gets to provide the restored image as an input. *)
Definition fragment n s ticket x :=
 if SourceCall.equalTicket ticket (DirectPaste.clock (doc s)) then
 if Nat.leb (IntentTransfer.hi x) (length (raw (doc s))) then
   let m:=mode (survey (S n)) in
   PasteIntent.desired refs p m (themeOf m) x (raw (doc s))
 else None else None.
Definition expected n s a:=
 match a with
 | Present | Trim _ _=>Some (reopened (S n) s)
 | Move back depth permit _ _=>Some (reopened (S n) (roll ceiling back depth permit s))
 | Edit (LocalInput input) _ _ _ _ | Recover (LocalInput input) _ _ _=>
      InputIntent.execute (DirectPaste.clock (doc s)) (reopened n s) input
 | Edit (FragmentInput ticket x) _ _ _ _ | Recover (FragmentInput ticket x) _ _ _=>
      fragment n s ticket x
 | Insert x _ _ cmd=>if IntentTransfer.matches x cmd then
       let m:=mode (survey (S n)) in
       PasteIntent.desired refs p m (themeOf m) x (raw (doc s))
       else None
 end.
(* A diagnostic is a property of the cold interpretation, even when the
   widget and the owner projection agree. History is allowed to restore
   an older version that already contained a damaged source line. *)
Definition safe s a u:=
 match a with
 | Edit (LocalInput input) _ _ _ _ | Recover (LocalInput input) _ _ _=>
   andb (ReopenIntent.safe (raw (doc s)) (raw (doc u)))
        (TerminalProjection.replay (raw (doc s)) (terminalReceipt input) (raw (doc u)))
 | Edit (FragmentInput _ _) _ _ _ _ | Recover (FragmentInput _ _) _ _ _ | Insert _ _ _ _=>
    ReopenIntent.safe (raw (doc s)) (raw (doc u))
 | _=>true end.
Definition accept n s a u:=
 andb (IntentTape.agrees (expected n s a) (observed (S n) u)) (safe s a u).
Fixpoint audit n s actions:option Fault:=
 if RootCoherence.agrees p decoder survey n s then
   match actions with
   | []=>None
   | a::t=>match project p ceiling s a with
     | None=>Some (Outside n)
     | Some u=>if accept n s a u then audit (S n) u t else Some (Effect n) end end
 else Some (Surface n).
Lemma same_root n s:RootCoherence.agrees p decoder survey n s=true ->
 observed n s=reopened n s.
Proof.
 intro H. apply (IntentTape.shared p). exact (proj1 (RootCoherence.sound _ _ _ _ _ H)).
Qed.
Lemma entry n s events:audit n s events=None ->
 RootCoherence.agrees p decoder survey n s=true.
Proof. destruct events;cbn [audit];destruct (RootCoherence.agrees _ _ _ _ _);congruence. Qed.
Lemma coherence events:forall n s,audit n s events=None ->
 RootCoherence.audit p ceiling decoder survey n s events=None.
Proof.
 induction events as [|a tail IH];intros n s H;cbn [RootCoherence.audit];
 rewrite (entry _ _ _ H);[reflexivity|].
 cbn [audit] in H. destruct (RootCoherence.agrees _ _ _ _ _);[|discriminate].
 destruct (project _ _ _ _) as [u|];[|discriminate].
 destruct (accept _ _ _ _);[now apply IH|discriminate].
Qed.
Definition verified n s a u:=
 observed n s=reopened n s /\
 expected n s a=Some (observed (S n) u) /\
 observed (S n) u=reopened (S n) u /\ safe s a u=true.
Theorem prefix n s actions t :
 Steps p limit cap ceiling s actions t ->
 forall more,audit n s (actions++more)=None ->
 audit n s actions=None /\ audit (n+length actions) t more=None.
Proof.
 intro T. revert n. induction T as [s|s a u rest t A B IH];intros n more Q.
 - rewrite <-plus_n_O. split;[cbn [audit];now rewrite (entry _ _ _ Q)|exact Q].
 - cbn [app audit] in Q. destruct (RootCoherence.agrees _ _ _ _ _) eqn:P;[|discriminate].
   rewrite (projects _ _ _ _ _ _ _ A) in Q.
   destruct (accept _ _ _ _) eqn:C;[|discriminate].
   cbn [audit length]. rewrite P,(projects _ _ _ _ _ _ _ A),C,<-plus_n_Sm.
   exact (IH (S n) more Q).
Qed.
Theorem each n s actions t:
 Steps p limit cap ceiling s actions t ->audit n s actions=None ->
 forall before action after,actions=before++action::after ->
 exists v u,Steps p limit cap ceiling s before v /\ Step p limit cap ceiling v action u /\
  Steps p limit cap ceiling u after t /\ verified (n+length before) v action u.
Proof.
 intros T C before action after ->.
 destruct (SessionHistory.cut _ _ _ _ before _ _ _ _ T) as [v [u [P [A B]]]].
 destruct (prefix _ _ _ _ P _ C) as [_ H].
 exists v,u. split;[exact P|]. split;[exact A|]. split;[exact B|].
 pose proof (entry _ _ _ H) as J. cbn [audit] in H. rewrite J,(projects _ _ _ _ _ _ _ A) in H.
 destruct (accept _ _ _ _) eqn:E;[|discriminate].
 unfold accept in E. apply andb_iff in E as [E S0].
 split;[now apply same_root|]. split;[apply IntentTape.exact;exact E|].
 split;[apply same_root;exact (entry _ _ _ H)|exact S0].
Qed.

(* Provenance of a single separator is the pre-edit native argument.
   Showing the new paragraph at a different y or with a new cursor cannot
   provide a second grant over its surviving glyphs. *)
Definition protected n s a u:=
 match a with
 | Edit (LocalInput input) _ _ _ _ | Recover (LocalInput input) _ _ _=>
   forall w doc revision backward deferred root pre r tail grids,
   operation input=atBreak w doc revision (length pre) backward deferred ->
   observed n s=IntentTape.sheet (root::pre++IntentTape.Start r::tail) grids ->
   observed (S n) u=IntentTape.sheet (root::pre++tail) grids /\
   joinedFrame deferred (observed (S n) u) (IntentTape.sheet (root::pre++tail) grids) /\
   forall before old after f c next rest,
    tail=before++IntentTape.Glyph (IntentTape.stable old) c f::after ->
    skipn (S (length pre+length before)) (IntentTape.tape (observed (S n) u))=
      IntentTape.Glyph (IntentTape.stable next) c f::rest ->
    SemanticProgram.code old=SemanticProgram.code next
 | _=>True end.
Lemma break_effect n s a u:verified n s a u ->protected n s a u.
Proof.
 intros [L [Q R]]. unfold expected in Q. rewrite <-L in Q.
 destruct a as [[input|ticket x] k m pt inputCommand|[input|ticket x] m pt inputCommand| | | |];try exact I;
   apply InputIntent.bound_effect in Q as [_ Q];cbn [protected];
   intros w doc revision backward deferred root pre r tail grids E H;
   rewrite E,H in Q;apply IntentTape.exact in Q.
 all:assert (U:observed (S n) u=IntentTape.sheet (root::pre++tail) grids)
       by now apply separator_call in Q.
 all:split;[exact U|].
 all:split;[now apply final_geometry|].
 all:intros before old after f c next rest D A;subst tail;
     destruct (SemanticProgram.code old) eqn:O,(SemanticProgram.code next) eqn:N;
     try reflexivity;
     pose proof (no_reclassification w doc revision backward deferred root pre r before old after f c
       grids (observed (S n) u) next rest ltac:(congruence) A) as X;
     assert (Z:false=true) by (rewrite <-X;exact Q);discriminate.
Qed.
Definition installed n s u ticket x :=
 ticket=DirectPaste.clock (doc s) /\
 IntentTransfer.hi x<=length (raw (doc s)) /\
 ReopenIntent.protected (raw (doc s)) (raw (doc u)) /\
 PasteIntent.delivered refs p (mode (survey (S n))) (themeOf (mode (survey (S n))))
       x (raw (doc s)) (observed (S n) u) /\
 PasteIntent.gridResult p (mode (survey (S n))) (themeOf (mode (survey (S n))))
       x (observed (S n) u).
Lemma after_fragment n s u ticket x :
 fragment n s ticket x=Some (observed (S n) u) ->
 ReopenIntent.safe (raw (doc s)) (raw (doc u))=true ->
 installed n s u ticket x.
Proof.
 unfold fragment. destruct (SourceCall.equalTicket _ _) as [E|];[|discriminate].
 destruct (Nat.leb _ _) eqn:L;[|discriminate]. intros P S0.
 pose proof (PasteIntent.exact_paste _ _ _ _ _ _ _ P) as D.
 split;[exact E|]. split;[now apply le_bool|]. split;[now apply ReopenIntent.after_edit|].
 split;[exact D|exact (PasteIntent.has_grid _ _ _ _ _ _ _ D)].
Qed.
Definition imported n s a u:=
 match a with
 | Edit (FragmentInput ticket x) _ _ _ _ | Recover (FragmentInput ticket x) _ _ _=>
     installed n s u ticket x
 | Insert x _ _ cmd=>IntentTransfer.receipt x (doc s) cmd (doc u) /\
     PasteIntent.delivered refs p (mode (survey (S n))) (themeOf (mode (survey (S n))))
       x (raw (doc s)) (observed (S n) u) /\
     PasteIntent.gridResult p (mode (survey (S n))) (themeOf (mode (survey (S n))))
       x (observed (S n) u) /\
     (forall left right,IntentTransfer.incoming x<>[] ->
       PasteIntent.seams x (raw (doc s)) left right ->
       let all:=left++IntentTransfer.incoming x++right in
       raw (doc u)=InlineOwners.wire all /\
       OwnerSequence.decode refs (raw (doc u))=OwnerSequence.Done (InlineOwners.content all)) /\
     ReopenIntent.protected (raw (doc s)) (raw (doc u))
 | Edit (LocalInput input) _ _ _ _ | Recover (LocalInput input) _ _ _=>
     ReopenIntent.protected (raw (doc s)) (raw (doc u)) /\
     TerminalProjection.consistent (raw (doc s)) (terminalReceipt input) (raw (doc u)) /\
     revision input=DirectPaste.clock (doc s) /\
     IntentTape.frames (observed (S n) u)=IntentTape.frames (observed n s) /\
     match operation input with
     | Number i ordinal=>NumberedSurface.required i ordinal (observed (S n) u) /\
                         NumberedSurface.required i ordinal (reopened (S n) u)
     | InputEvent cap x=>IMEIntent.history cap (observed n s) x
     | _=>True end
 | _=>True end.
Lemma import_effect base n s a u:
 Evidence p limit cap ceiling base s a u ->
 verified n s a u ->imported n s a u.
Proof.
 intros D [L [Q [R Safe]]]. unfold expected in Q.
 destruct a as [[i|ticket x] k m pt c|[i|ticket x] m pt c| | |input m pt cmd|];try exact I.
 2,4:exact (after_fragment _ _ _ _ _ Q Safe).
 1,2:apply andb_iff in Safe as [Safe Grant];split;[apply ReopenIntent.after_edit;exact Safe|
   split;[apply TerminalProjection.delivered;exact Grant|];apply InputIntent.bound_effect in Q as [B Q];
   split;[exact B|split;[rewrite L;exact (unchanged_frames _ _ _ Q)|]]].
 1,2:destruct (operation i);try exact I;
   [rewrite <-R;split;exact (NumberedSurface.at_position _ _ _ _ Q)|apply IMEIntent.replayHistory].
 destruct (IntentTransfer.matches input cmd) eqn:M;[|discriminate].
 destruct D as [_ [_ [_ [_ [_ [_ [W _]]]]]]].
 pose proof (IntentTransfer.native _ _ _ _ M W) as Wire.
 pose proof (PasteIntent.exact_paste _ _ _ _ _ _ _ Q) as T.
 split;[exact Wire|]. split;[exact T|]. split;[exact (PasteIntent.has_grid _ _ _ _ _ _ _ T)|].
 split;[|apply ReopenIntent.after_edit;exact Safe].
 intros left right N Edges all.
 destruct (PasteIntent.constructive refs p (mode (survey (S n))) (themeOf (mode (survey (S n))))
   input (raw (doc s)) left right N Edges) as [A [B _]].
 destruct Wire as [_ [_ [V _]]]. rewrite V. exact (conj A B).
Qed.
Inductive Passed:nat->Session->list Action->Session->Prop:=
 | Begin n s:Passed n s [] s
 | Next n s a u rest t:RootCoherence.agrees p decoder survey n s=true ->
     Step p limit cap ceiling s a u ->accept n s a u=true ->
     Passed (S n) u rest t ->Passed n s (a::rest) t.
Definition failure n s events t fault:=
 exists pre v rest,events=pre++rest /\ Passed n s pre v /\
 let i:=n+length pre in
 match fault with
 | Surface j=>j=i /\ RootCoherence.agrees p decoder survey i v=false /\
      Steps p limit cap ceiling v rest t
 | Effect j=>j=i /\ RootCoherence.agrees p decoder survey i v=true /\
      exists a u after,rest=a::after /\ Step p limit cap ceiling v a u /\
      (expected i v a<>Some (observed (S i) u) \/ safe v a u=false) /\ Steps p limit cap ceiling u after t
 | Outside _=>False end.
Theorem first n s events t fault:
 Steps p limit cap ceiling s events t ->audit n s events=Some fault ->
 failure n s events t fault.
Proof.
 intro T. revert n. induction T as [s|s a u more t A B IH];intros n H;cbn [audit] in H.
 - destruct (RootCoherence.agrees _ _ _ _ _) eqn:P;[discriminate|].
   injection H as <-. exists [],s,[]. split;[reflexivity|]. split;[constructor|].
   cbn [length]. rewrite <-plus_n_O. split;[reflexivity|]. split;[exact P|constructor].
 - destruct (RootCoherence.agrees _ _ _ _ _) eqn:P.
   + rewrite (projects _ _ _ _ _ _ _ A) in H. destruct (accept _ _ _ _) eqn:E.
     * destruct (IH _ H) as [pre [v [rest [J [K W]]]]].
       exists (a::pre),v,rest. split;[now rewrite J|]. split;[econstructor;eassumption|].
       cbn [length Nat.add] in *. rewrite <-plus_n_Sm. exact W.
     * injection H as <-. exists [],s,(a::more). split;[reflexivity|]. split;[constructor|].
       cbn [length]. rewrite <-plus_n_O. split;[reflexivity|]. split;[exact P|].
       exists a,u,more. split;[reflexivity|]. split;[exact A|]. split;[|exact B].
       unfold accept in E. destruct (safe s a u) eqn:Z;[left|now right].
       intro Q. apply IntentTape.exact in Q. rewrite Q in E. discriminate.
   + injection H as <-. exists [],s,(a::more). split;[reflexivity|]. split;[constructor|].
     cbn [length]. rewrite <-plus_n_O. split;[reflexivity|]. split;[exact P|]. econstructor;eassumption.
Qed.
End Trace.

(* A single decision is shared by storage, rendering and operation
   intent. No second result can discharge a failure of this run. *)
Theorem from_open p limit cap ceiling refs themeOf supplied
 base rich ticket rows caret events final :
 Lifetime.legal ceiling ticket ->length base<=cap ->
 let read:=OwnerSurface.reader refs themeOf in
 let start:=initial base rich ticket rows caret in
 let survey:=surveyFor supplied events in
 Steps p limit cap ceiling start events final ->
 match audit p ceiling refs themeOf survey 0 start events with
 | Some fault=>failure p limit cap ceiling refs themeOf survey 0 start events final fault
 | None=>
   AuthorityTrace.boundVersions p limit cap ceiling read survey base start events final /\
   OwnerRead.all_versions p limit cap ceiling refs themeOf survey start events final /\
   OwnerView.each p limit cap ceiling refs themeOf survey base start events final /\
   TransferClosure.imports p limit cap ceiling read survey base start events final /\
   OwnerView.agrees refs themeOf survey (length events) final /\
   (forall pre a post,events=pre++a::post ->
      exists s u,let index:=length pre in
      Steps p limit cap ceiling start pre s /\ Step p limit cap ceiling s a u /\
      Steps p limit cap ceiling u post final /\
      verified p ceiling refs themeOf survey index s a u /\
      protected p survey index s a u /\
      imported p refs themeOf survey index s a u)
 end.
Proof.
 intros L C read start survey T.
 destruct (audit _ _ _ _ _ _ _ _) as [fault|] eqn:H;[now apply first|].
 pose proof (coherence _ _ _ _ _ _ _ _ H) as O.
 pose proof (OwnerView.from_open p limit cap ceiling refs themeOf supplied base rich ticket rows caret events final L C T)
    as V. cbv zeta in V. fold read start survey in V. fold read in O. rewrite O in V.
 destruct V as [B [A [I F]]]. split;[exact B|].
 split;[exact (OwnerRead.every p limit cap ceiling refs themeOf survey start events final base B)|].
 split;[exact A|].
 split;[exact I|]. split;[exact F|]. intros pre a post E.
 destruct (each p limit cap ceiling refs themeOf survey 0 start events final T H pre a post E)
   as [s [u [X [Y [Z Q]]]]].
 exists s,u. split;[exact X|]. split;[exact Y|]. split;[exact Z|].
 split;[exact Q|]. split;[exact (break_effect _ _ _ _ _ _ _ _ _ Q)|].
 pose proof (cold base rich ticket rows caret ceiling cap L C) as U.
 pose proof (proj1 (SessionHistory.run _ _ _ _ _ _ _ _ U X)) as G.
 pose proof (proj1 (proj2 (SessionHistory.one _ _ _ _ _ _ _ _ G Y))) as D.
 exact (import_effect _ _ _ _ _ _ _ _ _ _ _ _ D Q).
Qed.
