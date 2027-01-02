(* Derive packet reductions from the kernel terms after generating the
   unconditional frontier. Failed or unavailable measurements keep their
   original indices. No completed machine state is supplied by a packet. *)
Require Import Opening NativeCodec Generated Simplify Signals.
Lemma entire_log {D} p cuts (a:InvocationPair D):
 (forall j,j<=Datatypes.length cuts->atRank p cuts a j=true)->
 syncPoint p a=None.
Proof.
 intro A. destruct (syncPoint p a) as [n|] eqn:K;[|reflexivity].
 specialize (A _ (rankBound n (chronology a) cuts)).
 unfold atRank in A. rewrite K in A. destruct (nat_dec _ _);congruence.
Qed.
Ltac rank_guards :=
 lazymatch goal with
 | B:?j<=S ?n|-_ =>
   destruct j as [|j];[assumption|apply le_S_n in B;rank_guards]
 | B:?j<=O|-_ =>inversion B;subst;assumption
 end.
Ltac unify_log :=
 lazymatch goal with
 | H:atRank ?p ?cuts ?a _=true|-syncPoint ?p ?a=None=>
   apply (entire_log p cuts a);cbn [Datatypes.length];intros j B;rank_guards
 end.
Definition checkBit p:=
 if signal p then compareBytes (option_map fst (recordedPair p))
                               (option_map snd (recordedPair p))
 else NegativeExit.
Lemma accepted_bytes p:
 decided (checkBit p)=true->signal p=true->
 exists x,recordedPair p=Some (x,x).
Proof.
 unfold checkBit. destruct (signal p);[|discriminate].
 intros H _. destruct (resolved_bytes _ _ H) as [a [L R]].
 destruct (recordedPair p) as [[x y]|];[|discriminate].
 cbn [option_map fst snd] in L,R. exists a;congruence.
Qed.
Lemma input_bytes original r:
 decided (compareBytes (Some original) (source image callPlan ByteString r))=true->
 matchInput image callPlan ByteString wire_dec original r=true.
Proof.
 intro H. destruct (resolved_bytes _ _ H) as [b [B S]]. injection B as <-.
 unfold matchInput. rewrite S. destruct (wire_dec _ _);congruence.
Qed.
Lemma read_first o v:
 decided (compareBytes (Some o) (option_map fst v))=true->
 Some o=Some (fst (otherwise (o,o) v)).
Proof.
 intro E. destruct (resolved_bytes _ _ E) as [b [A B]]. destruct v as [[x y]|];[|discriminate].
 injection A as <-. now injection B as <-.
Qed.

Fixpoint certifiedIds (xs:list (nat*Reading)):=match xs with
 | []=>[] | (k,r)::more=>if decided r then k::certifiedIds more else certifiedIds more end.
(* Replace the final equality only. The constructors preserve exactly
   the implications in the generated proposition, in their original
   order. A successful observation can discharge its leaf. A divergence
   cannot be charged to it when an earlier guard was disabled. *)
Inductive Reduced (r:Prop):Prop->Prop->Prop:=
 | replaceEquality {A:Type} (x y:A):
   (x=y <-> r)->Reduced r (x=y) r
 | retainCondition (a P Q:Prop):
   (a->Reduced r P Q)->Reduced r (a->P) (a->Q).
Lemma same_claim r P Q:Reduced r P Q->(P<->Q).
Proof.
 induction 1 as [A x y R|a P Q T IH];[exact R|].
 split;intros H K;[apply (proj1 (IH K))|apply (proj2 (IH K))];exact (H K).
Qed.
Lemma true_read r P Q:Reduced r P Q->r->Q.
Proof.
 induction 1 as [A x y T|a P Q T IH];[auto|].
 intros E K. exact (IH K E).
Qed.
Lemma exact_match x:decided (compareBytes (Some x) (Some x))=true.
Proof.
 pose proof (exact_bytes (Some x) (Some x)) as E.
 destruct (compareBytes _ _) eqn:B;[intuition discriminate|reflexivity| |reflexivity].
 destruct E as [u [v [L [R [N _]]]]]. injection L as <-. injection R as <-. contradiction.
Qed.
Lemma read_start_iff d r:
 matchInput image callPlan ByteString wire_dec d r=true <->
 decided (compareBytes (Some d) (source image callPlan ByteString r))=true.
Proof.
 split;[|apply input_bytes]. unfold matchInput.
 destruct (source _ _ _ _) as [o|];[|discriminate].
 destruct (wire_dec d o) as [->|N];[intros;apply exact_match|discriminate].
Qed.
Lemma read_left_iff d v:present v=true->
 (Some d=Some (fst (otherwise (d,d) v)) <->
 decided (compareBytes (Some d) (option_map fst v))=true).
Proof.
 intro H. split;[|apply read_first].
 destruct v as [[x y]|];[|discriminate]. injection 1 as ->. apply exact_match.
Qed.
Lemma observed_agreement p x:recordedPair p=Some (x,x)->decided (checkBit p)=true.
Proof.
 unfold checkBit;intros ->;destruct (signal p);[apply exact_match|reflexivity].
Qed.
Record Survey (fs:list Formula):=surveyOf {
 report:list (nat*Reading);
 substitutions:forall k r,member (k,r) report->
   exists P Q,member (k,P) fs /\ Reduced (decided r=true) P Q
}.
Arguments report {fs}.
Arguments substitutions {fs}.
Arguments surveyOf {fs}.
Definition noSurvey:Survey [].
Proof. refine (surveyOf [] _);intros k r []. Defined.
Definition defer {fs} f (tail:Survey fs):Survey (f::fs).
Proof.
 refine (surveyOf (report tail) _). intros k r E.
 destruct (substitutions tail k r E) as [P [Q [M T]]].
 exists P,Q. split;[now right|exact T].
Defined.
Definition query {fs} k (P Q:Prop) r (proof_:Reduced (decided r=true) P Q) (tail:Survey fs):
 Survey ((k,P)::fs).
Proof.
 refine (surveyOf ((k,r)::report tail) _).
 intros i s [E|M].
 - injection E as -> ->. exists P,Q. split;[now left|exact proof_].
 - destruct (substitutions tail i s M) as [R [U [A K]]].
   exists R,U. split;[now right|exact K].
Defined.
Ltac open_premises :=
 repeat lazymatch goal with
 | |-Reduced _ (restricted ?a ?P) _=>refine (retainCondition _ (a=true) P _ _);intro
 | |-Reduced _ (?a->?P) _=>refine (retainCondition _ a P _ _);intro
 end;
 refine (replaceEquality _ _ _ _);fold callPlan in *.
Ltac linked_packet :=
 lazymatch goal with
 | B:negb (interrupted (observed (project ?lay (attach ?lay ?s ?e ?p))))=true|-_=>
   let X:=fresh "mapped" in pose proof (linked_reads lay s e p B) as X;
   cbv beta zeta delta [measuredPlan measuredImage measuredSites] iota in X;fold measuredSites in X
 end.
Ltac align_ingress :=
 open_premises;
 lazymatch goal with
 | |-matchInput _ _ _ _ _ _=true<->_=>
   linked_packet;
   lazymatch goal with
   | T:_ /\ _ /\ _ |- _ => rewrite <-(proj1 T);exact (read_start_iff _ _)
   end
 end.
Ltac link_left :=
 open_premises;
 lazymatch goal with
 | B:present (readBinding ?vm ?s ?c)=true|-Some _=Some _<->_=>
    linked_packet;
    lazymatch goal with
    | T:_ /\ _ /\ _ |- _ =>
      let R:=fresh "paired" in
      pose proof (proj1 (proj2 T) c ltac:(cbn [measuredPlan measuredSites prefix callPlan];step_path)) as R;
      rewrite <-R;exact (read_left_iff _ _ B)
    end
 end.
Ltac link_result :=
 open_premises;
 lazymatch goal with
 | B:present (readBinding ?vm ?s ?c)=true,
   T:sameBit (finish ?vm ?u) ?v=true,K:?v=Some true |-_ =>
   linked_packet;
   lazymatch goal with
   | J:_ /\ _ /\ _ |- _ =>
    let L:=fresh "prefix_" in
    let R:=fresh "suffix_" in
    let F:=fresh "status" in
    let Y:=fresh "recording" in
    let x:=fresh "x" in
    let A:=fresh "result" in
    let M:=fresh "proof_" in
    let W:=fresh "both" in
    let a:=match type of J with
      | source _ _ _ (receiptOf ?a)=_ /\ _=>constr:(a) end in
    assert (L:advance vm (prefix s) (start (receiptOf a))=Some c)
      by (cbn [prefix callPlan];step_path);
    assert (R:advance vm (suffix s) c=Some u)
      by (cbn [suffix callPlan];step_path);
    pose proof (full_signal vm s a c u ltac:(unify_log) L R T K) as F;
    pose proof (proj2 (proj2 J)) as Y;rewrite Y in F;
    pose proof (proj1 (proj2 J) c L) as W;
    cbv delta [callPlan observation] in W;
    split;[rewrite W;rewrite W in B;destruct (recordedPair _) as [[x A]|] eqn:M;
           [injection 1 as Z;subst A;eapply observed_agreement;exact M|discriminate]
          |intro M;destruct (accepted_bytes _ M F) as [x A];rewrite W,A;reflexivity]
   end
 end.
Ltac atomic_part Q :=
 lazymatch Q with
 | restricted _ ?P=>atomic_part P
 | _=>constr:(Q)
 end.
Ltac search_reads d packet :=
 lazymatch goal with
 | |-Survey []=>exact noSurvey
 | |-Survey ((?k,?Q)::?tail)=>
   let test:=atomic_part Q in
   first [
    lazymatch test with
    | matchInput _ _ _ _ _ _=true=>
       refine (query k Q _ (compareBytes (Some d) (recordedStart packet)) _ _);
         [solve [align_ingress]|]
    | Some _=Some _=>
       refine (query k Q _ (compareBytes (Some d) (option_map fst (recordedPair packet))) _ _);
         [solve [link_left]|]
    | runExpr _ _ _=Some true -> _=>
       refine (query k Q _ (checkBit packet) _ _);[solve [link_result]|]
    end |refine (defer _ _)];
   search_reads d packet
 end.
Section Trace.
Variable p:Packet.
Variable d:ByteString.
Variable e:Execution ByteString.
Definition recordingPlan:=summary ByteString wire_dec d (project abi (attach abi measuredSites e p)).
Definition extracted:Survey (openLeaves recordingPlan).
Proof.
 let leaves:=eval lazy beta iota zeta delta
   [openLeaves recordingPlan summary postpone establish finished] in (openLeaves recordingPlan) in
 change (Survey leaves);search_reads d p.
Defined.
Definition signals:=Eval lazy beta iota zeta delta [report extracted noSurvey defer query] in (report extracted).
Definition signalsAt:=Eval lazy beta iota zeta delta [signals map fst] in map (@fst nat Reading) signals.
End Trace.
Eval lazy in signalsAt.
Fixpoint separates (xs:list nat):bool:=
 match xs with
 | []=>true
 | i::more=>if memberDec i more then false else separates more end.
Lemma exact_label (xs:list Formula)
 (unique:separates (map (@fst nat Prop) xs)=true) k P Q:
 member (k,P) xs->member (k,Q) xs->P=Q.
Proof.
 induction xs as [|[i A] fs IH];[intros []|].
 cbn [separates map fst] in unique.
 destruct (memberDec i _) as [R|R];[discriminate|].
 intros [M|M] [N|N];[congruence| | |now apply IH].
 - injection M as -> _. exfalso;apply R. now apply (named _ _ Q).
 - injection N as -> _. exfalso;apply R. now apply (named _ _ P).
Qed.
Definition witnesses p d := certifiedIds (signals p d).
Theorem reduction p d e k r:
 member (k,r) (signals p d) ->
 exists P Q,member (k,P) (frontier (sourceProof image callPlan abi ByteString wire_dec d
                       (project abi (attach abi measuredSites e p)))) /\
 Reduced (decided r=true) P Q /\ (G ByteString wire_dec k d (attach abi measuredSites e p)<->Q).
Proof.
 intro F. destruct (substitutions (extracted p d e) k r F) as [P [Q [L H]]].
 exists P,Q. assert (A:member (k,P)
   (frontier (sourceProof image callPlan abi ByteString wire_dec d
                       (project abi (attach abi measuredSites e p))))).
 { apply (coversAll (recordingPlan p d e)). now left. }
 split;[exact A|]. split;[exact H|].
 split.
 - intro U. apply (proj1 (same_claim _ _ _ H)),U,A.
 - intros K B M.
   assert (B=P).
   { refine (exact_label _ _ _ _ _ M A). change (separates ids=true). vm_compute;reflexivity. }
   subst B. exact (proj2 (same_claim _ _ _ H) K).
Qed.
Lemma observed_witness k xs:
 member k (certifiedIds xs)->exists r,member (k,r) xs /\ decided r=true.
Proof.
 induction xs as [|[i r] t IH];[intros []|].
 cbn [certifiedIds]. destruct (decided r) eqn:V.
 - intros [->|H];[exists r;split;[now left|exact V]|].
   destruct (IH H) as [q [L B]]. exists q;split;[now right|assumption].
 - intro H. destruct (IH H) as [q [L B]]. exists q;split;[now right|assumption].
Qed.
Theorem derived p d k:member k (witnesses p d)->
 forall e,G ByteString wire_dec k d (attach abi measuredSites e p).
Proof.
 intros W e. destruct (observed_witness k _ W) as [r [L B]].
 destruct (reduction p d e k r L) as [P [Q [_ [C H]]]].
 apply H. exact (true_read _ P Q C B).
Qed.
Print Assumptions derived.
