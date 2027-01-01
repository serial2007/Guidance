(* The prepared-fragment path enters history through publishSlice, even
   when no Qt content notification is delivered. Its output, page
   ownership and version clock are all projections of that same call. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Native NativeEdit Rendering StringEditor
 Rank Balance Selection Restriction Damage ScopeBoundaries Reload Pieces Lifetime IndexedRows Edges
 WriteState OwnerVersions NativeEntries UnifiedEdit SourceCall SourceCallProgram.
Require PageUpdate PageSplice SourceSurvival Commands CommandProgram FencedCommand.

Record Input:=input {
 editor:UnifiedEdit.Object C_Editor_936a161c3931;
 start:nat; past:nat; inserted:string; maximum:nat;
 atEntry:Ticket; atPublish:Ticket
}.
Definition point i :=sourceSlice (editor i) (start i) (past i) (Some (inserted i)) None.
Definition prior v:=FencedCommand.beginDocument (asString (raw v)).
Definition clock v:=stamp (store v).
Definition call ceiling v i:=
 commitSlice (maximum i) ceiling (clock v) (atEntry i) (atPublish i) (prior v) (point i).
Definition relocated v i:=
 PageUpdate.project (start i) (past i-start i) (length (units (inserted i))) (pages v).
Definition resulting old input_ next t:=
 version (storeAt t (whole next [] (endingBasis (image (store old))))) (relocated old input_).
Definition execute ceiling v i:=
 match call ceiling v i with
 | Installed next None ticket=>Some (resulting v i next ticket)
 | _=>None end.
Definition published v i output :=
 CommandProgram.publishPayload (maximum i) (raw v) (start i) (past i) (units (inserted i))=Some output.

Theorem call_exact ceiling v i after :
 FencedCommand.encodable (raw v) ->
 execute ceiling v i=Some after ->
 atEntry i=clock v /\ atPublish i=clock v /\
 clock after=bump ceiling (clock v) /\ pages after=relocated v i /\
 soundRoot (image (store after)) /\ published v i (raw after).
Proof.
 intros E. unfold execute,call. rewrite commit_slice.
 unfold point,sourceSlice,requiredSlice,prior.
 change (source (FencedCommand.beginDocument (asString (raw v)))) with (asString (raw v)).
 rewrite E. change (spelling (Some (inserted i))) with (inserted i).
 destruct (Commands.expected _ _ _ _ _) as [target|] eqn:P;[|discriminate].
 unfold published,CommandProgram.publishPayload. rewrite Commands.arbitrary_slice,P.
 destruct (sameText _ _) as [S|S].
 - destruct (equalTicket _ _) as [X|];[|discriminate].
   cbn [reconcile]. destruct (equalTicket _ _) as [Y|];[|discriminate].
   intro H. injection H as <-. subst target. repeat split;try symmetry;assumption.
 - destruct (scalarInput _);[|discriminate].
   destruct (equalTicket _ _) as [X|];[|discriminate].
   cbn [reconcile]. destruct (andb _ _);[discriminate|].
   destruct (equalTicket _ _) as [Y|];[|discriminate].
   intro H. injection H as <-. repeat split;try symmetry;assumption.
Qed.

Definition effect base ceiling v i next :=
 atEntry i=clock v /\ atPublish i=clock v /\
 clock next=bump ceiling (clock v) /\ published v i (raw next) /\
 SourceSurvival.RetainedAfter base (raw next) (pages next) /\
 (forall j x,start i<=j ->j<start i+length (units (inserted i)) ->
    ~PageSplice.owns (pages next) j x) /\
 (forall j x,PageSplice.owns (pages next) j x <->
    (PageSplice.owns (pages v) j x /\ j<start i) \/
    (exists d,j=start i+length (units (inserted i))+d /\ PageSplice.owns (pages v) (past i+d) x)).
Theorem validated base ceiling capacity limit v i next :
 validVersion base ceiling capacity v ->
 FencedCommand.encodable (raw v) ->maximum i=limit ->limit<=capacity ->
 execute ceiling v i=Some next ->
 validVersion base ceiling capacity next /\ effect base ceiling v i next.
Proof.
 intros [L [R [Size W]]] E N C A.
 destruct (call_exact _ _ _ _ E A) as [X [Y [Z [M [S P]]]]].
 unfold published,CommandProgram.publishPayload in P.
 destruct (SourceSurvival.next_version _ _ _ _ _ _ _ _ W P) as [U [H T]].
 assert (B:length (raw next)<=capacity).
 { pose proof (SourceSurvival.published _ _ _ _ _ _ P) as V.
   destruct V as [l [x [r [I [J [K [O _]]]]]]].
   rewrite Commands.arbitrary_slice in P. unfold Commands.expected in P.
   destruct (andb _ _) eqn:F;[|discriminate].
   apply andb_iff in F as [_ [F _]%andb_iff]. apply andb_iff in F as [_ B].
   apply le_bool in B. rewrite N,I,!length_app,<-O,cancel_middle in B.
   rewrite J,!length_app.
   eapply trans;[|exact C]. rewrite (comm (length (units (inserted i))) (length r)),assoc.
   exact B. }
 split.
 - split;[change (Lifetime.legal ceiling (clock next));rewrite Z;now apply bounded_counter|].
   split;[exact S|]. split;[exact B|]. rewrite M. exact (proj1 U).
 - unfold effect. rewrite M. exact (conj X (conj Y (conj Z (conj P (conj U (conj H T)))))).
Qed.
Print Assumptions call_exact.
Print Assumptions validated.
