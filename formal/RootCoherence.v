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
