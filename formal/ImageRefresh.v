(* Resolve a file once for the editor. The displayed file replaces the
   missing base as a single unit, including its path and zero angle.
   Image observations are opaque, distinct values may look identical. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender IndexedRows ImageBaseProgram.
Require ImageRecord RotationProgram SourceLex.

Theorem fallback resolve read old displayed angle pixels :
 read (resolve old)=None -> read (resolve displayed)=Some pixels ->
 acquire resolve read old displayed angle=Some (base displayed (resolve displayed) pixels 0).
Proof. intros M D. unfold acquire. now rewrite M,D. Qed.
Lemma stable b event :
 name (receive b event)=name b /\ path (receive b event)=path b /\ angle (receive b event)=angle b.
Proof.
 unfold receive. destruct (name b) eqn:N;[auto|]. destruct (sameText (fst event) (path b));cbn [refresh name];now rewrite ?N.
Qed.
Lemma unchanged b event:fst event<>path b -> receive b event=b.
Proof. intro D. unfold receive. destruct (name b);[reflexivity|]. destruct (sameText _ _);congruence. Qed.
Fixpoint relevant file (events:list (Text*nat)):=match events with
 | []=>[] |h::t=>if sameText (fst h) file then h::relevant file t else relevant file t end.
Theorem events_exact events:forall b,
 notices b events=notices b (relevant (path b) events) /\
 path (notices b events)=path b /\ name (notices b events)=name b /\ angle (notices b events)=angle b.
Proof.
 induction events as [|e t IH];intro b;[repeat split|].
 cbn [notices relevant]. destruct (stable b e) as [N [P A]].
 destruct (IH (receive b e)) as [R [F [G K]]]. split.
 - rewrite P in R. rewrite R. destruct (sameText _ _) as [E|D];[reflexivity|now rewrite unchanged].
 - now rewrite F,G,K,P,N,A.
Qed.
Theorem live_identity resolve read old displayed angle data events latest :
 read (resolve old)=None -> read (resolve displayed)=Some data ->
 let active:=base displayed (resolve displayed) data 0 in
 acquire resolve read old displayed angle=Some active /\
 resolve old<>resolve displayed /\
 let refreshed:=finish latest (notices active events) in
 name refreshed=displayed /\ path refreshed=resolve displayed /\ ImageBaseProgram.angle refreshed=0 /\
 forall extra,finish latest (notices active (events++[(resolve old,extra)]))=refreshed.
Proof.
 intros M D active. split;[apply fallback;assumption|].
 assert (C:resolve old<>resolve displayed) by congruence. split;[exact C|].
 intro refreshed. destruct (events_exact events active) as [_ [P [N A]]].
 assert (S:forall b, name (finish latest b)=name b /\ path (finish latest b)=path b /\
      ImageBaseProgram.angle (finish latest b)=ImageBaseProgram.angle b).
 { intros [n p i r]. unfold finish. cbn [name path]. destruct n,p;try solve [repeat split].
   destruct (latest _);repeat split. }
 destruct (S (notices active events)) as [R [L Z]]. unfold refreshed. rewrite R,L,Z,N,P,A.
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. intro extra.
 assert (F:forall b,notices b (events++[(resolve old,extra)])=receive (notices b events) (resolve old,extra)).
 { clear R L Z N P A refreshed. induction events;intro b;[reflexivity|apply IHevents]. }
 rewrite F,unchanged;[reflexivity|]. rewrite P. exact C.
Qed.
Theorem stored_source asset rotate store b degrees final ref angle :
 publish rotate store asset b degrees=(final,Some (ref,angle)) ->
 angle=degrees /\ final=store (rotate (pixels b) degrees) /\
 ((name b<>[] /\ asset (name b)=true /\ ref=name b) \/ ref=store (pixels b)).
Proof.
 unfold publish. destruct (negb (Nat.eqb degrees 0));[|discriminate].
 destruct (name b),(asset _);cbn;intro E;injection E as -> <- <-;intuition discriminate.
Qed.
Print Assumptions live_identity.
Print Assumptions stored_source.
