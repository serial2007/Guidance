(* A single admission result for the actual history and its presentation.
   Neither the old nor the next spelling can be chosen by the observer.
   A negative result records a discrepancy in the proof domain. There is
   no error path in the application save interface. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering Native NativeEdit StringEditor
 Rank Balance Selection Restriction Damage ScopeBoundaries OwnerVersions
 FragmentState HistoryPublication SessionHistory ObservedSession.
Require RootCoherence SemanticProjection StructuralProgram CapturedRows
 Lifetime WriteState.

Record Decoded:=decoded {
 attributes:CapturedRows.Dictionary; rows:Blocks; tables:list StructuralProgram.Grid
}.
Section Trace.
Variable p limit cap ceiling:nat.
Variable read:bool->Text->Decoded.
Definition opened mode text :=
 let d:=read mode text in
 SemanticProjection.surface (CapturedRows.capture (attributes d) mode p (rows d)) (tables d).
Variable survey:nat->Observation.
Definition consistent n s :=
 let m:=mode (survey n) in
 let d:=read m (raw (doc s)) in
 map (CapturedRows.typed (dictionary (survey n)) m) (blocks s)=
   map (CapturedRows.typed (attributes d) m) (rows d) /\
 RootCoherence.faithful p opened survey n s.

Lemma from_root n s:RootCoherence.agrees p opened survey n s=true ->consistent n s.
Proof.
 intro Q. pose proof (RootCoherence.sound _ _ _ _ _ Q) as E.
 split;[|exact E]. destruct E as [_ [_ [_ [_ A]]]].
 apply SemanticProjection.native_gate_iff in Q as [_ [_ [U _]]].
 apply (f_equal (@length _)) in U. rewrite !map_length in U.
 cbn [seen surface RootCoherence.requested opened SemanticProjection.contents] in U.
 rewrite !CapturedRows.capture_length in U.
 apply (CapturedRows.across_dictionaries _ _ _ p);[exact U|apply A].
Qed.
Lemma not_uncovered start actions final :
 Steps p limit cap ceiling start actions final ->
 forall n rank,RootCoherence.audit p ceiling opened survey n start actions<>
                 Some (RootCoherence.Uncovered rank).
Proof.
 intro T. induction T as [s|s a u xs t A B IH];intros n rank;cbn [RootCoherence.audit];
 destruct (RootCoherence.agrees _ _ _ _ _);try discriminate.
 rewrite (projects _ _ _ _ _ _ _ A). apply IH.
Qed.
Definition boundVersions base start events final :=
 checked cap ceiling base final /\ consistent (length events) final /\
 (forall pre a post,events=pre++a::post ->
    exists s u,let n:=length pre in
    Steps p limit cap ceiling start pre s /\
    project p ceiling s a=Some u /\ Steps p limit cap ceiling u post final /\
    consistent n s /\ consistent (S n) u /\
    checked cap ceiling base s /\ checked cap ceiling base u /\
    Evidence p limit cap ceiling base s a u /\
    notice p cap survey n s u /\
    SemanticProjection.latest (seen p survey 0 start)
       (stream p ceiling survey 0 start pre)=seen p survey n s).

Lemma failed_first start events final :
 Steps p limit cap ceiling start events final ->
 forall n rank,RootCoherence.audit p ceiling opened survey n start events=
  Some (RootCoherence.Different rank) ->
 exists pre s post,events=pre++post /\ rank=n+length pre /\
   Steps p limit cap ceiling start pre s /\
   RootCoherence.agrees p opened survey rank s=false /\
   Steps p limit cap ceiling s post final /\
   (forall left a right,pre=left++a::right ->
     exists v,Steps p limit cap ceiling start left v /\ consistent (n+length left) v).
Proof.
 intro T. induction T as [s|s a u xs t A B IH];intros n rank H.
 - cbn [RootCoherence.audit] in H.
   destruct (RootCoherence.agrees _ _ _ _ _) eqn:E;[discriminate|].
   injection H as <-. exists [],s,[]. rewrite <-plus_n_O.
   repeat split;try assumption;try constructor. intros [|x l] f r F;discriminate.
 - cbn [RootCoherence.audit] in H. destruct (RootCoherence.agrees _ _ _ _ _) eqn:E.
   + rewrite (projects _ _ _ _ _ _ _ A) in H.
     destruct (IH _ _ H) as [pre [v [post [X [N [P [Q [R L]]]]]]]].
     exists (a::pre),v,post. cbn [app length]. rewrite <-plus_n_Sm.
     split;[now rewrite X|]. split;[exact N|]. split;[econstructor;eassumption|].
     split;[exact Q|]. split;[exact R|].
     intros [|y l] e r F.
     * exists s. rewrite <-plus_n_O. split;[constructor|now apply from_root].
     * injection F as <- F. destruct (L l e r F) as [w [O V]].
       exists w. split;[econstructor;eassumption|]. cbn [length]. now rewrite <-plus_n_Sm.
   + injection H as <-. exists [],s,(a::xs). rewrite <-plus_n_O.
     split;[reflexivity|]. split;[reflexivity|]. split;[constructor|].
     split;[exact E|]. split;[econstructor;eassumption|]. intros [|x l] f r F;discriminate.
Qed.

Theorem admitted base start events final :
 invariant base ceiling cap start ->
 Steps p limit cap ceiling start events final ->
 RootCoherence.audit p ceiling opened survey 0 start events=None ->
 boundVersions base start events final.
Proof.
 intros I T H.
 split;[apply SessionHistory.check;exact (proj1 (SessionHistory.run _ _ _ _ _ _ _ _ I T))|].
 split.
 - apply from_root. exact (proj2 (RootCoherence.prefix _ _ _ _ _ _ _ _ _ _ T [] H)).
 - intros pre a post E.
   destruct (RootCoherence.at_command _ _ _ _ _ _ _ _ _ _ I T H _ _ _ E)
      as [s [u [P [J [U [_ [_ K]]]]]]].
   exists s,u. cbn zeta. split;[exact P|]. split;[exact J|]. split;[exact U|].
   subst events. destruct (RootCoherence.cut _ _ _ _ _ _ _ _ _ _ P _ H) as [_ M].
   cbn [Nat.add RootCoherence.audit] in M.
   destruct (RootCoherence.agrees _ _ _ _ _) eqn:Q;[|discriminate].
   rewrite J in M. split;[exact (from_root _ _ Q)|].
   split;[apply from_root;exact (RootCoherence.audit_start _ _ _ _ _ _ _ M)|exact K].
Qed.
End Trace.

(* The only successful result includes the complete chronological
   trace and the typed re-read. A projection failure carries its first
   failing version and all earlier versions are known to agree. *)
Theorem from_open p limit cap ceiling read supplied base rich ticket initialRows caret events final :
 Lifetime.legal ceiling ticket ->length base<=cap ->
 let start:=initial base rich ticket initialRows caret in
 let survey:=surveyFor supplied events in
 Steps p limit cap ceiling start events final ->
 let check:=RootCoherence.audit p ceiling (opened p read) survey 0 start events in
 match check with
 | None=>
   boundVersions p limit cap ceiling read survey base start events final /\
   length (stream p ceiling survey 0 start events)=length events /\
   SemanticProjection.latest (seen p survey 0 start) (stream p ceiling survey 0 start events)=
    seen p survey (length events) final
 | Some (RootCoherence.Different rank)=>
   exists pre s post,events=pre++post /\ rank=length pre /\
   Steps p limit cap ceiling start pre s /\
   RootCoherence.agrees p (opened p read) survey rank s=false /\
   Steps p limit cap ceiling s post final /\
   (forall left a right,pre=left++a::right ->
     exists v,Steps p limit cap ceiling start left v /\
           consistent p read survey (length left) v)
 | Some (RootCoherence.Uncovered _)=>False end.
Proof.
 intros L C start survey T check.
 unfold check. destruct (RootCoherence.audit _ _ _ _ _ _ _) as [[rank|rank]|] eqn:E.
 - exact (failed_first p limit cap ceiling read survey _ _ _ T _ _ E).
 - exact (not_uncovered p limit cap ceiling read survey _ _ _ T _ _ E).
 - destruct (session_from_open p limit cap ceiling supplied base rich ticket initialRows caret events final L C T)
      as [_ [N [V _]]].
   split;[apply admitted;[apply cold;assumption|exact T|exact E]|exact (conj N V)].
Qed.
Print Assumptions from_open.
