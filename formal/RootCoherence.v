(* A proof-domain check, never a save veto. An action supplies no new
   source, no second observation of history and no expected frame. Even
   the initial screen must agree with the same reader on the same root.
   The reader is fixed for the trace and receives only the logical mode
   and source. A Qt observation is not a reader contract. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Selection Restriction Damage ScopeBoundaries OwnerVersions HistoryPublication
 SessionHistory ObservedSession.
Require SemanticProjection SemanticProgram Lifetime WriteState.

Section Authority.
Variable p limit capacity ceiling:nat.
Variable decode:bool->Text->SemanticProjection.Surface.
Variable survey:nat->Observation.

Definition requested n s :=
 decode (mode (survey n)) (raw (doc s)).
Definition agrees n s :=
 SemanticProjection.nativeGate (mode (survey n)) (seen p survey n s) (requested n s).
Definition faithful n s :=
 SemanticProjection.observedAs p (mode (survey n)) (seen p survey n s) (requested n s).

Lemma sound n s:agrees n s=true ->faithful n s.
Proof. apply SemanticProjection.gate_evidence. Qed.
Theorem unique n i s t :
 agrees n s=true -> agrees i t=true ->
 raw (doc s)=raw (doc t) ->mode (survey n)=mode (survey i) ->
 SemanticProjection.appearance p (mode (survey n)) (seen p survey n s)=
 SemanticProjection.appearance p (mode (survey i)) (seen p survey i t).
Proof.
 intros X Y D M. pose proof (proj1 (sound _ _ X)) as L.
 pose proof (proj1 (sound _ _ Y)) as R. rewrite L,R. unfold requested. now rewrite D,M.
Qed.

(* None denotes the absence of a discrepancy, never a fabricated
   witness of a successful native action. Missing coverage and a
   disagreement on a materialized revision are distinct outcomes. *)
Inductive Fault:=Different (at_:nat) | Uncovered (at_:nat).
Fixpoint audit n s actions :=
 if agrees n s then
   match actions with
   | []=>None
   | a::t=>match project p ceiling s a with
      | None=>Some (Uncovered n)
      | Some u=>audit (S n) u t end end
 else Some (Different n).
Theorem prefix n s actions t :
 Steps p limit capacity ceiling s actions t ->
 forall rest,audit n s actions=None ->
 audit n s (actions++rest)=audit (n+length actions) t rest /\
 agrees (n+length actions) t=true.
Proof.
 intro H. revert n. induction H as [s|s a u tail t A B IH];intros n rest Q.
 - rewrite <-plus_n_O. cbn [audit] in Q. destruct (agrees n s) eqn:E;[auto|discriminate].
 - cbn [audit] in Q. destruct (agrees n s) eqn:E;[|discriminate].
   rewrite (projects _ _ _ _ _ _ _ A) in Q.
   cbn [app audit length]. rewrite E,(projects _ _ _ _ _ _ _ A),<-plus_n_Sm.
   exact (IH (S n) rest Q).
Qed.
Lemma audit_start n s events :audit n s events=None ->agrees n s=true.
Proof. destruct events;cbn [audit];destruct (agrees n s);congruence. Qed.
Theorem cut n s actions t :
 Steps p limit capacity ceiling s actions t ->
 forall rest,audit n s (actions++rest)=None ->
 audit n s actions=None /\ audit (n+length actions) t rest=None.
Proof.
 intro T. revert n. induction T as [s|s a u tail t A B IH];intros n rest Q.
 - rewrite <-plus_n_O. split;[cbn [audit];now rewrite (audit_start _ _ _ Q)|exact Q].
 - cbn [app audit] in Q. destruct (agrees n s) eqn:E;[|discriminate].
   rewrite (projects _ _ _ _ _ _ _ A) in Q.
   cbn [audit length]. rewrite E,(projects _ _ _ _ _ _ _ A),<-plus_n_Sm.
   exact (IH (S n) rest Q).
Qed.
Theorem rejected_at n s actions t rank :
 Steps p limit capacity ceiling s actions t ->
 audit n s actions=Some (Different rank) ->
 exists before u later,actions=before++later /\ rank=n+length before /\
 Steps p limit capacity ceiling s before u /\ agrees rank u=false /\
 Steps p limit capacity ceiling u later t.
Proof.
 intro T. revert n. induction T as [s|s a u tail t A B IH];intros n F.
 - cbn [audit] in F. destruct (agrees n s) eqn:E;[discriminate|]. injection F as <-.
   exists [],s,[]. rewrite <-plus_n_O. repeat split;auto;constructor.
 - cbn [audit] in F. destruct (agrees n s) eqn:E.
   + rewrite (projects _ _ _ _ _ _ _ A) in F.
     destruct (IH _ F) as [pre [v [post [C [N [P [D R]]]]]]].
     exists (a::pre),v,post. cbn [app length]. rewrite <-plus_n_Sm.
     split;[now rewrite C|]. split;[exact N|]. split;[econstructor;eassumption|auto].
   + injection F as <-. exists [],s,(a::tail). rewrite <-plus_n_O.
     split;[reflexivity|]. split;[reflexivity|]. split;[constructor|].
     split;[exact E|econstructor;eassumption].
Qed.

(* A restored, joined or recovered version cannot use a certificate for
   another revision. Each transition is tied to both its incident frames. *)
Theorem at_command base start actions final :
 invariant base ceiling capacity start ->
 Steps p limit capacity ceiling start actions final ->audit 0 start actions=None ->
 forall pre a post,actions=pre++a::post ->
 exists s t,let n:=length pre in
   Steps p limit capacity ceiling start pre s /\
   project p ceiling s a=Some t /\
   Steps p limit capacity ceiling t post final /\
   faithful n s /\ faithful (S n) t /\
   checked capacity ceiling base s /\ checked capacity ceiling base t /\
   Evidence p limit capacity ceiling base s a t /\
   notice p capacity survey n s t /\
   SemanticProjection.latest (seen p survey 0 start)
     (stream p ceiling survey 0 start pre)=seen p survey n s.
Proof.
 intros I T H pre a post E. subst actions.
 destruct (SessionHistory.cut _ _ _ _ _ _ _ _ _ T) as [s [t [P [A B]]]].
 pose proof (projects _ _ _ _ _ _ _ A) as J.
 pose proof (proj1 (SessionHistory.run _ _ _ _ _ _ _ _ I P)) as V.
 destruct (SessionHistory.one _ _ _ _ _ _ _ _ V A) as [W [G _]].
 destruct (bind_command p limit capacity ceiling survey start pre s a t post P A)
    as [N [_ [L _]]].
 destruct (cut 0 _ _ _ P _ H) as [_ M]. cbn [Nat.add audit] in M.
 destruct (agrees (length pre) s) eqn:Q;[|discriminate]. rewrite J in M.
 exists s,t. cbn zeta. split;[exact P|]. split;[exact J|]. split;[exact B|].
 split;[apply sound;exact Q|]. split;[apply sound;exact (audit_start _ _ _ M)|].
 split;[apply SessionHistory.check;exact V|]. split;[apply SessionHistory.check;exact W|].
 exact (conj G (conj N L)).
Qed.
End Authority.
Print Assumptions at_command.
Print Assumptions rejected_at.
Print Assumptions unique.
