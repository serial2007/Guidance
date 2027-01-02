(* A physical observation is addressed by its dynamic occurrence and
   object pointer. Addresses are data, never branch or return oracles.
   Their agreement with the interpreter is a residual, not an axiom. *)
Require Export Replay.
Record Access := access {site:Id; operandId:Id; occurrence:nat; address:Z}.
Definition Coordinate:Type:=(nat*Z)%type.
Fixpoint recording (where_ slot:Id) events:option Coordinate :=
 match events with
 | []=>None
 | r::t=>if andb (I.eqb (site r) where_) (I.eqb (operandId r) slot)
         then Some (occurrence r,address r) else recording where_ slot t end.
Fixpoint sample {D} (events:list (Event D)) n ptr:option D :=
 match events,n with
 | [],_=>None
 | e::_,O=>atPointer ptr (captures e)
 | _::tail,S k=>sample tail k ptr end.
Definition observe {D} (r:Run D) (c:option Coordinate):option D:=
 match c with Some (n,ptr)=>sample (logData r) n ptr|None=>None end.
Definition measured {D} slot (c:option (Cursor D)):option Coordinate :=
 match c with
 | None=>None
 | Some u=>match lookup (regs (active (now u))) slot with
   | None=>None
   | Some v=>if defined v then Some (Datatypes.length (past u),raw v) else None end end.

Definition alignedLog {D} (r:Run D) (c:Cursor D):=
 forall k addr,sample (logData r) (Datatypes.length (past c)+k) addr=sample (rest c) k addr.
Lemma originAligned {D} (a:Run D):alignedLog a (start a).
Proof. intros k addr;reflexivity. Qed.
Lemma segmentAligned {D} (a:Run D) p dest c u:
 alignedLog a c->segment p dest c=Some u->alignedLog a u.
Proof.
 destruct c as [s es h]. unfold segment;cbn [now rest past].
 revert s h. induction es as [|e es IH];intros s h A;
   cbn [until];destruct (match stack s with []=>I.eqb (pc s) dest|_=>false end);
   try (intro E;inversion E;subst;auto;fail);try discriminate.
 destruct (enact p s e) as [t|b|] eqn:N;try discriminate.
 apply (IH t (s::h)). intros k ptr. specialize (A (S k) ptr).
 cbn [past rest Datatypes.length Nat.add] in *.
 assert (K:forall n m,n+S m=S (n+m)).
 { induction n;intro m;cbn;[reflexivity|now rewrite IHn]. }
 now rewrite K in A.
Qed.
Lemma observe_measured {D} (a:Run D) slot c:
 alignedLog a c->observe a (measured slot (Some c))=observeAt slot (Some c).
Proof.
 intro L. unfold measured,observeAt.
 destruct (lookup (regs (active (now c))) slot) as [v|];
   [destruct (defined v) eqn:T|];try (destruct (rest c);reflexivity).
 specialize (L 0 (raw v)). assert (K:forall n,n+0=n) by (induction n;cbn;congruence).
 rewrite K in L. unfold observe. rewrite L. destruct (rest c);reflexivity.
Qed.

(* Structural preimage of equality through a partial observation. *)
Definition preimage {A B:Type} (f:A->B) (x y:A)
 (r:ProofOf (x=y)):ProofOf (f x=f y).
Proof.
 refine (proof (frontier r) _ _).
 - intro H;now rewrite (discharge r H).
 - intro N;apply (explain r). intro E;apply N;now rewrite E.
Defined.

Definition transportLeft {A:Type} {x y z:A} (E:x=y) (r:ProofOf (y=z)):ProofOf (x=z).
Proof.
 refine (proof (frontier r) _ _).
 - intro H. exact (eq_trans E (discharge r H)).
 - intro N. apply (explain r). intro Y;exact (N (eq_trans E Y)).
Defined.
Section Native.
Variable p:Program.
Variable plan:Schedule.
Variable D:Type.
Variable dec:forall a b:D,{a=b}+{a<>b}.
Definition exitCoordinate d a :=
 match encode p plan D dec d a with
 | Some w=>measured (decodedReg plan) (segment p (decodedPC plan) w)
 | None=>None end.
Lemma exit_read d a:output p plan D dec d a=observe a (exitCoordinate d a).
Proof.
 unfold output,exitCoordinate,encode.
 destruct (matchInput p plan D dec d a);[|reflexivity].
 destruct (segment p (encodedPC plan) (start a)) as [w|] eqn:W;[|reflexivity].
 cbn [decode]. destruct (segment p (decodedPC plan) w) as [u|] eqn:U;[|reflexivity].
 symmetry. apply observe_measured.
 eapply segmentAligned;[eapply segmentAligned;[apply originAligned|exact W]|exact U].
Qed.
Definition native (a:Run D) events :=
 observe a (recording (decodedPC plan) (decodedReg plan) events).
Definition chainProof d (a:Run D) events : ProofOf (Some d=native a events).
Proof.
 pose (sub:=proofPlan p plan D dec d a).
 pose (stamp:=recording (decodedPC plan) (decodedReg plan) events).
 refine (relay (option_dec dec) sub _).
 refine (transportLeft (exit_read d a)
   (preimage (observe a) (exitCoordinate d a) stamp (pending (Datatypes.length (keys sub)) _))).
Defined.
Definition stableNative ids:=forall d a events,keys (chainProof d a events)=ids.
Definition requirement k d a events :=
 forall P,member (k,P) (frontier (chainProof d a events))->P.
Lemma collect ids (fixed:stableNative ids) d a es:
 (forall k,member k ids->requirement k d a es) -> satisfies (frontier (chainProof d a es)).
Proof.
 intros H k Q M. refine (H k _ Q M). rewrite <-(fixed d a es). now apply (named _ _ Q).
Qed.
Theorem physical_sufficient ids (fixed:stableNative ids) d a es:
 (forall k,member k ids->requirement k d a es) -> native a es=Some d.
Proof. intro H. symmetry. exact (discharge _ (collect ids fixed d a es H)). Qed.
Definition physical_failure ids (fixed:stableNative ids) d a es
 (N:native a es<>Some d):{k:nat|member k ids /\ ~requirement k d a es}.
Proof.
 destruct (explain (chainProof d a es) (fun E=>N (eq_sym E))) as [k F].
 exists k. split.
 - rewrite <-(fixed d a es);now apply found.
 - destruct F as [Q [M H]]. intro K. exact (H (K _ M)).
Defined.
Theorem model_sufficient ids (fixed:stableNative ids) d a es:
 (forall k,member k ids->requirement k d a es) ->
 satisfies (frontier (proofPlan p plan D dec d a)).
Proof.
 intros H. pose proof (collect ids fixed d a es H) as S.
 unfold chainProof,relay in S. apply parts in S. exact (proj1 S).
Qed.
End Native.
