(* Construct the observations from the same sequence that advances
   durable content and sparse history. No observation of the previous
   document is supplied separately for an individual callback. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Native NativeEdit Rendering StringEditor
 Rank Balance Selection Restriction Damage Lifetime WriteState OwnerVersions
 FragmentState HistorySelection DirectedHistory HistoryPublication SessionHistory.
Require CapturedRows RecoveryInputs DirectPaste SemanticProjection StructuralProgram
 StructuralRoute QtCalls QtSliceProgram BodyProjection AuthoredFormat
 ScopeBoundaries PageSplice.

(* This is the partial projection onto the proved local and recovery
   domains. None is not a response of the C++ save interface. *)
Definition project p ceiling s action :=
 match action with
 | Edit _ k m caret c=>
   let cmd:=author k p s (target m) c in
   match planned s cmd with
   | Some (bs,offer)=>Some (installMode s m (committed ceiling (doc s) cmd bs offer) caret)
   | None=>None end
 | Recover _ m caret c=>
   match RecoveryInputs.bindings c p (blocks s) (target m) (doc s) with
   | Some xs=>Some (installMode s m (RecoveryInputs.nextVersion ceiling c p
        (blocks s) (target m) (doc s) xs) caret)
   | None=>None end
 | Move back cap permit _ _=>Some (roll ceiling back cap permit s)
 | Trim a b=>Some (trimmed a b s)
 | Insert _ m caret input=>
   match DirectPaste.execute ceiling (doc s) input with
   | Some next=>Some (installMode s m next caret) |None=>None end
 | Present=>Some s
 end.
Theorem projects p limit cap ceiling s a u :
 Step p limit cap ceiling s a u ->project p ceiling s a=Some u.
Proof.
 intro T. destruct T as [s req k m caret c bs offer cmd A P R|s req m caret c sites A B R| | |s req m caret input next A E L C T| ];
  cbn [project];try reflexivity.
 - fold cmd. now rewrite P.
 - now rewrite B.
 - now rewrite T.
Qed.
Record Observation := observation {
 mode:bool; dictionary:CapturedRows.Dictionary;
 grids:Blocks->list StructuralProgram.Grid;
 notices:list QtCalls.Event
}.
Definition surface p k rows:=
 SemanticProjection.surface (CapturedRows.capture (dictionary k) (mode k) p rows) (grids k rows).
Definition after p k s:=
 SemanticProjection.act (notices k) (surface p k (blocks s)).
Fixpoint follow p ceiling (survey:nat->Observation) n s events :=
 match events with
 | []=>[]
 | a::rest=>match project p ceiling s a with
   | None=>[]
   | Some u=>after p (survey (S n)) u::follow p ceiling survey (S n) u rest end
 end.

(* At write boundaries the history event already carries its format
   dictionary and mode. Do not choose another pair for its display. *)
Definition attach a q :=
 let chooseMode m k:=observation m k (grids q) (notices q) in
 match a with
 | Edit _ k _ _ c=>chooseMode (OwnerVersions.pure c) k
 | Recover _ _ _ c=>chooseMode (RecoveryInputs.pure c) (RecoveryInputs.dictionary c)
 | _=>q end.
Fixpoint sampleAt (xs:list Action) n q :=
 match xs,n with
 | h::_,0=>attach h q
 | _::t,S k=>sampleAt t k q
 | [],_=>q end.
Definition surveyFor (supplied:nat->Observation) xs i:=
 match i with 0=>supplied 0 |S n=>sampleAt xs n (supplied i) end.
Lemma at_position supplied prefix a rest :
 surveyFor supplied (prefix++a::rest) (S (length prefix))=
 attach a (supplied (S (length prefix))).
Proof.
 cbn [surveyFor]. generalize (supplied (S (length prefix))).
 induction prefix;intro q;[reflexivity|apply IHprefix].
Qed.

Section Series.
Variable p limit cap ceiling:nat.
Variable survey:nat->Observation.
Definition seen i s:=surface p (survey i) (blocks s).
Definition stream n s:=follow p ceiling survey n s.
Lemma step_record s a u n rest :
 Step p limit cap ceiling s a u ->
 stream n s (a::rest)=after p (survey (S n)) u::stream (S n) u rest.
Proof. intro S0. unfold stream. cbn [follow]. now rewrite (projects _ _ _ _ _ _ _ S0). Qed.
Lemma join s acts t: Steps p limit cap ceiling s acts t ->
 forall n rest,
 stream n s (acts++rest)=stream n s acts++stream (n+length acts) t rest.
Proof.
 intro H. induction H as [s|s a u more t A B IH];intros n rest.
 - now rewrite <-plus_n_O.
 - cbn [app length]. rewrite !step_record with (u:=u) by exact A.
   rewrite IH,<-plus_n_Sm. reflexivity.
Qed.
Theorem latest s acts t: Steps p limit cap ceiling s acts t ->
 forall n,SemanticProjection.latest (seen n s) (stream n s acts)=seen (n+length acts) t.
Proof.
 intro H. induction H as [s|s a u more t A B IH];intro n.
 - now rewrite <-plus_n_O.
 - rewrite (step_record _ _ _ _ _ A). cbn [length SemanticProjection.latest after SemanticProjection.sampled].
   rewrite <-plus_n_Sm. exact (IH (S n)).
Qed.
Lemma count s acts t: Steps p limit cap ceiling s acts t ->
 forall n,length (stream n s acts)=length acts.
Proof.
 intro H. induction H as [s|s a u more t A B IH];intro n;[reflexivity|].
 rewrite (step_record _ _ _ _ _ A). cbn [length]. now rewrite IH.
Qed.

Definition read s:=map (QtSliceProgram.unitAt p) (CapturedRows.rawBlocks p (blocks s)).
Lemma same_units n s:SemanticProjection.read p (seen n s)=read s.
Proof. exact (proj1 (CapturedRows.body_index _ (mode (survey n)) p (blocks s))). Qed.
Lemma raw_units n s:SemanticProjection.nativeText (seen n s)=CapturedRows.rawBlocks p (blocks s).
Proof.
 unfold SemanticProjection.nativeText.
 change (firstn (length (QtSliceProgram.wire
             (CapturedRows.rows (dictionary (survey n)) (mode (survey n)) p (blocks s)))-1)
      (QtSliceProgram.wire (CapturedRows.rows (dictionary (survey n)) (mode (survey n)) p (blocks s)))=
      CapturedRows.rawBlocks p (blocks s)).
 rewrite CapturedRows.wire_matches. destruct (blocks s);[reflexivity|].
 rewrite length_app,cancel_end,keep_prefix. reflexivity.
Qed.
Definition basis s u b:=
 StructuralProgram.basis (raw (doc s)) (StructuralProgram.previousExport b)
    (BodyProjection.body p (read s)) (BodyProjection.body p (read u))
    (StructuralProgram.liveExport b) (StructuralProgram.noSurvivors b)
    (StructuralProgram.attemptsOf b) (StructuralProgram.cellsOf b)
    (StructuralProgram.currentRoot b) (StructuralProgram.currentSize b)
    (StructuralProgram.draftWire b) (StructuralProgram.siblingWire b).

Definition candidate n s u :=
 let pure:=mode (survey (S n)) in let old:=seen n s in let live:=seen (S n) u in
 forall decode b,
    let actual:=basis s u b in
    let pair:=SemanticProjection.resolve pure live decode actual in
    (snd pair=true ->SemanticProjection.observedAs p pure live (decode (fst pair))) /\
    (SemanticProjection.appearance p pure live<>SemanticProjection.appearance p pure old ->
     SemanticProjection.appearance p pure (decode (fst pair))=SemanticProjection.appearance p pure old ->
     snd pair=false /\ fst pair=StructuralProgram.liveExport b /\
     forall tables,SemanticProjection.eligible actual tables pair=false).
Definition notice n s u :=
 let signals:=notices (survey (S n)) in
 SemanticProjection.Physical.receipt p cap (read s) signals /\
 (QtCalls.truthful p (read s) signals ->
  forall value,QtCalls.run p cap (read s) signals=Some value ->
   value=QtCalls.observedEnd p (read s) signals /\
   (value=read u ->
    (StructuralProgram.equivalent (mode (survey (S n))) (SemanticProjection.project p (seen (S n) u))
        (SemanticProjection.project p (seen n s))=true <->
      value=read s /\
      map SemanticProjection.signature (SemanticProjection.contents (seen (S n) u))=
        map SemanticProjection.signature (SemanticProjection.contents (seen n s)) /\
      map (StructuralRoute.visibleGrid (mode (survey (S n)))) (grids (survey (S n)) (blocks u))=
        map (StructuralRoute.visibleGrid (mode (survey (S n)))) (grids (survey n) (blocks s)) /\
      SemanticProjection.contents (seen (S n) u)<>[]))).

Theorem bind_command start prefix s a u rest :
 Steps p limit cap ceiling start prefix s ->
 Step p limit cap ceiling s a u ->
 let n:=length prefix in
 notice n s u /\ candidate n s u /\
 SemanticProjection.latest (seen 0 start) (stream 0 start prefix)=seen n s /\
 stream 0 start (prefix++a::rest)=
    stream 0 start prefix++after p (survey (S n)) u::stream (S n) u rest.
Proof.
 intros P A n.
 assert (Cut:stream 0 start (prefix++a::rest)=
   stream 0 start prefix++after p (survey (S n)) u::stream (S n) u rest).
 { rewrite (join _ _ _ P 0 (a::rest)). cbn [Nat.add]. now rewrite (step_record _ _ _ _ _ A). }
 pose proof (latest _ _ _ P 0) as Old. change (SemanticProjection.latest (seen 0 start)
       (stream 0 start prefix)=seen n s) in Old.
 destruct (SemanticProjection.at_every_action p (mode (survey (S n))) cap (seen 0 start)
    _ _ _ _ Cut) as [_ [Ph [Q [Hit _]]]].
 rewrite Old in Ph,Q,Hit.
 change (SemanticProjection.sampled (after p (survey (S n)) u)) with (seen (S n) u) in Q,Hit.
 rewrite (same_units n s) in Ph,Q. rewrite (same_units (S n) u) in Q.
 split;[exact (conj Ph Q)|].
 split;[|exact (conj Old Cut)]. intros decode b.
 destruct (Hit decode (basis s u b)) as [R T]. split;[exact R|].
 intros D H. exact (proj2 (T D) H).
Qed.
End Series.
Print Assumptions bind_command.

(* Bind each observer by event rank so that two equal operations may
   receive different native notifications. The action supplies its own
   dictionary and mode for a write. *)
Theorem session_from_open p limit cap ceiling supplied base html ticket rows caret actions final :
 Lifetime.legal ceiling ticket ->length base<=cap ->
 let start:=initial base html ticket rows caret in
 let survey:=surveyFor supplied actions in
 Steps p limit cap ceiling start actions final ->
 checked cap ceiling base final /\
 length (stream p ceiling survey 0 start actions)=length actions /\
 SemanticProjection.latest (seen p survey 0 start) (stream p ceiling survey 0 start actions)=
    seen p survey (length actions) final /\
 (forall prefix a rest,actions=prefix++a::rest ->
   let n:=length prefix in
   survey (S n)=attach a (supplied (S n)) /\
   exists s u,Steps p limit cap ceiling start prefix s /\
     project p ceiling s a=Some u /\ Steps p limit cap ceiling u rest final /\
     checked cap ceiling base s /\ checked cap ceiling base u /\
     Evidence p limit cap ceiling base s a u /\
     notice p cap survey n s u /\ candidate p survey n s u /\
     SemanticProjection.latest (seen p survey 0 start) (stream p ceiling survey 0 start prefix)=
       seen p survey n s /\
     (doc u=doc s \/ precedes (stamp (store (doc s))) (stamp (store (doc u)))) /\
     (doc final=doc u \/ precedes (stamp (store (doc u))) (stamp (store (doc final))))).
Proof.
 intros L Size start survey T.
 destruct (every_action p limit cap ceiling base html ticket rows caret actions final L Size T)
   as [V Each].
 split;[exact V|]. split;[exact (count p limit cap ceiling survey _ _ _ T 0)|].
 split;[exact (latest p limit cap ceiling survey _ _ _ T 0)|].
 intros prefix a rest F n. split.
 - unfold survey,n. rewrite F. apply at_position.
 - destruct (Each _ _ _ F) as [s [u [P [A [R [I [E [U [D Y]]]]]]]]].
   destruct (bind_command p limit cap ceiling survey _ _ _ _ _ rest P A) as [Q [H [K _]]].
   exists s,u. split;[exact P|]. split;[exact (projects _ _ _ _ _ _ _ A)|].
   split;[exact R|]. split;[exact I|]. split;[exact U|]. split;[exact E|].
   split;[exact Q|]. split;[exact H|]. split;[exact K|]. exact (conj D Y).
Qed.
Print Assumptions session_from_open.
