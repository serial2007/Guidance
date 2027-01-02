(* Specialization of the history admission to a concrete source reader.
   The theme supplies format keys and their decorations only. It cannot
   supply a second text, object, language, row order or grouping. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Native NativeEdit Rendering StringEditor
 Rank Balance Selection Restriction Damage ScopeBoundaries OwnerVersions
 HistoryPublication SessionHistory ObservedSession.
Require FragmentState SemanticProgram CapturedRows AuthoredFormat OwnerPath
 SourceMarkup OwnerSequence InlineOwners OwnerPublication AuthorityTrace
 ClipboardOrigin TransferClosure RootCoherence RecoveryPath AnchorStream
 CodeStream StyledPayload RowIntervals Lifetime DirectPaste ClipboardDelivery.

Require Import OwnerSurface.
Require OwnerRows OwnerCells OwnerOffer.

(* This is a clause on any version of the very same trace. The decoder
   consumes only the persisted root. Its result determines both the
   exposed payload and all admitted cells on the screen. *)
Definition agrees refs themeOf (survey:nat->Observation) n s :=
 forall entries,raw (doc s)=InlineOwners.wire entries ->
 let t:=themeOf (mode (survey n)) in
 let wanted:=InlineOwners.content entries in
 (forall cuts,OwnerPublication.receipt refs (readFile (pieces cuts (raw (doc s)))) entries) /\
 map (ClipboardOrigin.packetRow (dictionary (survey n))) (blocks s)=
   map (packet t) (layout t wanted) /\
 OwnerCells.delivered t wanted (map (ClipboardOrigin.packetRow (dictionary (survey n))) (blocks s)) /\
 OwnerRows.delivery t wanted (map (ClipboardOrigin.packetRow (dictionary (survey n))) (blocks s)).
Theorem observed refs themeOf survey n s :
 TransferClosure.outward (reader refs themeOf) survey n s ->
 agrees refs themeOf survey n s.
Proof.
 intros [F _] entries W t wanted. split.
 - intro cuts. rewrite read_pieces,W. apply OwnerPublication.read_back.
 - unfold reader in F. rewrite W,InlineOwners.any_sequence in F. rewrite F.
   pose proof (numbered t (layout t wanted) []) as H.
   split;[exact H|]. split;[apply OwnerCells.same_cells|apply OwnerRows.same_selection];exact H.
Qed.

(* At an insertion the new source equation is a conclusion. Only the
   surviving, non-rewritten left and right contexts have to line up. *)
Definition installed refs themeOf (survey:nat->Observation) n s cmd u:=
 forall middle pre post,middle<>[] ->
 DirectPaste.inserted cmd=ClipboardDelivery.surround pre post (InlineOwners.wire middle) ->
 exists l removed r,raw (doc s)=l++removed++r /\
 length l=DirectPaste.start cmd /\ length removed=DirectPaste.past cmd-DirectPaste.start cmd /\
 forall left right,l++units pre=OwnerPublication.leftEdge left ->
 units post++r=OwnerPublication.rightEdge right ->
 let all:=left++middle++right in
 let t:=themeOf (mode (survey n)) in
 raw (doc u)=InlineOwners.wire all /\
 (forall cuts,OwnerPublication.receipt refs (readFile (pieces cuts (raw (doc u)))) all) /\
 map (ClipboardOrigin.packetRow (dictionary (survey n))) (blocks u)=
    map (packet t) (layout t (InlineOwners.content all)) /\
 OwnerOffer.installed refs t left middle
    (map (ClipboardOrigin.packetRow (dictionary (survey n))) (blocks u)) /\
 OwnerCells.delivered t (InlineOwners.content all)
    (map (ClipboardOrigin.packetRow (dictionary (survey n))) (blocks u)) /\
 OwnerRows.delivery t (InlineOwners.content all)
    (map (ClipboardOrigin.packetRow (dictionary (survey n))) (blocks u)).
Theorem insertion refs themeOf survey n s cmd u :
 OwnerPublication.recovered (doc s) cmd (doc u) ->
 agrees refs themeOf survey n u ->installed refs themeOf survey n s cmd u.
Proof.
 intros P A middle pre post M E.
 destruct (P _ _ _ E) as [l [removed [r [B [L [K [U _]]]]]]].
 exists l,removed,r. split;[exact B|]. split;[exact L|]. split;[exact K|].
 intros left right X Y all t.
 assert (W:raw (doc u)=InlineOwners.wire all).
 { unfold all. rewrite U,OwnerPublication.assembled by assumption.
   now rewrite (app_assoc l (units pre)),X,Y. }
 destruct (A _ W) as [Q [R T]].
 split;[exact W|]. split;[exact Q|]. split;[exact R|].
 split;[exact (OwnerOffer.through_version refs t left middle right _ M R)|exact T].
Qed.

Section Trace.
Variable p limit capacity ceiling:nat.
Variable refs:SourceMarkup.Attributes.
Variable themeOf:bool->Theme.
Let read:=reader refs themeOf.
Variable survey:nat->Observation.
Variable base:Text.
Variable start:Session.
Variable events:list Action.
Variable final:Session.
Definition each :=
 forall history action rest,events=history++action::rest ->
 exists s u,let n:=length history in
 Steps p limit capacity ceiling start history s /\
 project p ceiling s action=Some u /\ Steps p limit capacity ceiling u rest final /\
 agrees refs themeOf survey n s /\ agrees refs themeOf survey (S n) u /\
 Evidence p limit capacity ceiling base s action u /\
 (action=Present -> u=s) /\
 match action with
 | Insert _ _ _ cmd=>OwnerPublication.recovered (doc s) cmd (doc u) /\
      installed refs themeOf survey (S n) s cmd u
 | _=>True end.
Lemma all_transitions :
 TransferClosure.every_cut p limit capacity ceiling read survey base start events final ->each.
Proof.
 intros B history action rest E.
 destruct (B _ _ _ E) as [s [u [T [J [R [L [F [D [W [_ M]]]]]]]]]].
 exists s,u. split;[exact T|]. split;[exact J|]. split;[exact R|].
 split;[now apply observed|]. split;[now apply observed|].
 split;[exact W|]. split;[exact D|]. destruct action;try exact I.
 split;[exact M|]. apply insertion;[exact M|now apply observed].
Qed.
End Trace.

Theorem from_open p limit cap ceiling refs themeOf supplied base rich ticket rows caret events final :
 Lifetime.legal ceiling ticket ->length base<=cap ->
 let read:=reader refs themeOf in
 let start:=initial base rich ticket rows caret in
 let survey:=surveyFor supplied events in
 Steps p limit cap ceiling start events final ->
 match RootCoherence.audit p ceiling (AuthorityTrace.opened p read) survey 0 start events with
 | None=>
   AuthorityTrace.boundVersions p limit cap ceiling read survey base start events final /\
   each p limit cap ceiling refs themeOf survey base start events final /\
   TransferClosure.imports p limit cap ceiling read survey base start events final /\
   agrees refs themeOf survey (length events) final
 | Some (RootCoherence.Different rank)=>
   exists pre s post,events=pre++post /\ rank=length pre /\
   Steps p limit cap ceiling start pre s /\
   RootCoherence.agrees p (AuthorityTrace.opened p read) survey rank s=false /\
   Steps p limit cap ceiling s post final /\
   (forall left a right,pre=left++a::right ->
      exists v,Steps p limit cap ceiling start left v /\
           agrees refs themeOf survey (length left) v)
 | Some (RootCoherence.Uncovered _)=>False end.
Proof.
 intros L C read start survey T.
 pose proof (TransferClosure.from_open p limit cap ceiling read supplied base rich ticket rows caret events final L C T)
    as F. cbv zeta in F. fold start survey in F.
 destruct (RootCoherence.audit _ _ _ _ _ _ _) as [[rank|rank]|];[|exact F|].
 - destruct F as [pre [s [post [E [N [P [A [R G]]]]]]]].
   exists pre,s,post. split;[exact E|]. split;[exact N|]. split;[exact P|].
   split;[exact A|]. split;[exact R|]. intros left a right J.
   destruct (G _ _ _ J) as [v [V W]]. exists v. split;[exact V|].
   apply observed. exact (ClipboardOrigin.feed _ _ _ _ _ W).
 - destruct F as [B [E [I [O _]]]]. split;[exact B|].
   split;[now apply all_transitions|]. split;[exact I|]. now apply observed.
Qed.
Print Assumptions from_open.
