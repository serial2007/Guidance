(* One trace, one admission. Every selection, including one made after a
   paste, observes the actual endpoint of that prefix. A presentation
   command cannot mutate the source. A transfer is addressed in the same
   trace in which it is installed, not in an independently certified run. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Native NativeEdit Rendering StringEditor
 Rank Balance Selection Restriction Damage ScopeBoundaries OwnerVersions
 HistoryPublication SessionHistory ObservedSession.
Require Lifetime ClipboardTransferProgram ClipboardDelivery ClipboardTrace
 ClipboardRoundTrip ClipboardOrigin RootCoherence AuthorityTrace SourceSurvival
 DirectPaste CapturedRows SemanticProjection PageSplice OwnerPublication.

Section Trace.
Variable p limit cap ceiling:nat.
Variable read:bool->Text->AuthorityTrace.Decoded.
Variable survey:nat->Observation.
Variable base:Text.
Variable start:Session.
Variable events:list Action.
Variable final:Session.

Definition outward n s :=
 let reader:=read (mode (survey n)) (raw (doc s)) in
 let before:=map (ClipboardOrigin.packetRow (dictionary (survey n))) (blocks s) in
 let after:=map (ClipboardOrigin.packetRow (AuthorityTrace.attributes reader)) (AuthorityTrace.rows reader) in
 before=after /\
 forall a count,firstn count (skipn a before)=firstn count (skipn a after).

Definition every_cut :=
 forall pre a post,events=pre++a::post ->
   exists s u,let n:=length pre in
     Steps p limit cap ceiling start pre s /\ project p ceiling s a=Some u /\
     Steps p limit cap ceiling u post final /\
     outward n s /\ outward (S n) u /\ (a=Present ->u=s) /\
     Evidence p limit cap ceiling base s a u /\ notice p cap survey n s u /\
     match a with
     | Insert _ _ _ cmd=>OwnerPublication.recovered (doc s) cmd (doc u)
     | _=>True end.

Definition imports :=
 forall history rest req m point token above below sites observations field block text lang
    actual self lo hi maximum first last pre post protect wave,
 let c:=ClipboardDelivery.authored field block text lang in
 ClipboardTrace.observedCode token (above++c::below) sites observations (length above)=Some actual ->
 let cmd:=ClipboardTrace.envelope self lo hi maximum first last pre post protect wave actual in
 let action:=Insert req m point cmd in
 events=history++action::rest ->
 exists s u,
   Steps p limit cap ceiling start history s /\
   project p ceiling s action=Some u /\ Steps p limit cap ceiling u rest final /\
   outward (length history) s /\ outward (S (length history)) u /\
   first=DirectPaste.clock (doc s) /\ last=DirectPaste.clock (doc s) /\
   DirectPaste.clock (doc u)=Lifetime.bump ceiling (DirectPaste.clock (doc s)) /\
   ClipboardTransferProgram.owner actual=field /\
   ClipboardTransferProgram.data actual=units text /\
   ClipboardTransferProgram.fenced actual=block /\
   (exists l removed r,raw (doc s)=l++removed++r /\ length l=lo /\ length removed=hi-lo /\
      raw (doc u)=l++units pre++ClipboardRoundTrip.storage protect wave actual++units post++r) /\
   ClipboardRoundTrip.retrieved wave c (selected (raw (doc u)) (lo+length (units pre))
                     (length (ClipboardRoundTrip.storage protect wave actual))) /\
   SourceSurvival.RetainedAfter base (raw (doc u)) (pages (doc u)) /\
   (forall j x,lo<=j ->j<lo+length (units (DirectPaste.inserted cmd)) ->
     ~PageSplice.owns (pages (doc u)) j x).

Lemma export_at_prefix :
 AuthorityTrace.boundVersions p limit cap ceiling read survey base start events final ->
 every_cut.
Proof.
 intros [_ [_ Each]] pre a post E.
 destruct (Each _ _ _ E) as [s [u [P [J [T [L [R [_ [_ [D [N _]]]]]]]]]]].
 exists s,u. split;[exact P|]. split;[exact J|]. split;[exact T|].
 split;[exact (ClipboardOrigin.feed _ _ _ _ _ L)|].
 split;[exact (ClipboardOrigin.feed _ _ _ _ _ R)|]. split.
 - intro Eq. subst a. now injection J.
 - split;[exact D|]. split;[exact N|].
   destruct a;try exact I.
   destruct D as [_ [_ [_ [_ [_ [_ [W _]]]]]]]. now apply OwnerPublication.published.
Qed.
Lemma install_at_prefix :
 AuthorityTrace.boundVersions p limit cap ceiling read survey base start events final ->
 imports.
Proof.
 intros B history rest req m point token above below sites observations field block text lang
   actual self lo hi maximum first last pre post protect wave c O cmd action E.
 rewrite E in B.
 destruct (ClipboardTrace.inserted_occurrence p limit cap ceiling read survey base start final
   history rest req m point token above below sites observations field block text lang actual self lo hi
   maximum first last pre post protect wave O B)
   as [s [u [P [J [T [L [R [_ [_ K]]]]]]]]].
 exists s,u. split;[exact P|]. split;[exact J|]. split;[exact T|].
 split;[exact (ClipboardOrigin.feed _ _ _ _ _ L)|].
 split;[exact (ClipboardOrigin.feed _ _ _ _ _ R)|exact K].
Qed.
End Trace.

Theorem from_open p limit cap ceiling read supplied base rich ticket rows caret events final :
 Lifetime.legal ceiling ticket ->length base<=cap ->
 let start:=initial base rich ticket rows caret in
 let survey:=surveyFor supplied events in
 Steps p limit cap ceiling start events final ->
 match RootCoherence.audit p ceiling (AuthorityTrace.opened p read) survey 0 start events with
 | None=>
   AuthorityTrace.boundVersions p limit cap ceiling read survey base start events final /\
   every_cut p limit cap ceiling read survey base start events final /\
   imports p limit cap ceiling read survey base start events final /\
   outward read survey (length events) final /\
   SemanticProjection.latest (seen p survey 0 start) (stream p ceiling survey 0 start events)=
    seen p survey (length events) final
 | Some (RootCoherence.Different rank)=>
   exists pre s post,events=pre++post /\ rank=length pre /\
   Steps p limit cap ceiling start pre s /\
   RootCoherence.agrees p (AuthorityTrace.opened p read) survey rank s=false /\
   Steps p limit cap ceiling s post final /\
   (forall left a right,pre=left++a::right ->
      exists v,Steps p limit cap ceiling start left v /\
           AuthorityTrace.consistent p read survey (length left) v)
 | Some (RootCoherence.Uncovered _)=>False end.
Proof.
 intros L C start survey T.
 pose proof (AuthorityTrace.from_open p limit cap ceiling read supplied base rich ticket rows caret events final L C T)
    as F. cbv zeta in F. fold start survey in F.
 destruct (RootCoherence.audit _ _ _ _ _ _ _) as [[rank|rank]|];[exact F|exact F|].
 destruct F as [B [_ Latest]]. split;[exact B|].
 split;[now apply export_at_prefix|]. split;[now apply install_at_prefix|].
 split;[exact (ClipboardOrigin.feed _ _ _ _ _ (proj1 (proj2 B)))|exact Latest].
Qed.
Print Assumptions from_open.
