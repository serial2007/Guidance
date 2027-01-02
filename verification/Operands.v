(* Propagate an independently detected argument discrepancy along the
   actual proof tree, without changing a premise of the round trip. *)
Require Export Capture.
Definition broken {P} (r:ProofOf P):={k:nat |failed (frontier r) k}.
Definition branchLeft {A B C} (r:ProofOf A) (s:ProofOf B) f g:
 broken r->broken (@combine A B C r s f g).
Proof.
 intros [k K]. exists k. destruct K as [P [M N]]. exists P;split;[apply union;now left|assumption].
Defined.
Definition branchRight {A B C} (r:ProofOf A) (s:ProofOf B) f g:
 broken s->broken (@combine A B C r s f g).
Proof.
 intros [k K]. exists k. destruct K as [P [M N]]. exists P;split;[apply union;now right|assumption].
Defined.
Definition throughGuard k b {P} (r:ProofOf P):
 (b=true->broken r)->broken (guard k b r).
Proof.
 intro H. destruct b.
 - apply witnessGuard. exact (H eq_refl).
 - exists k,(false=true);split;[now left|discriminate].
Defined.
Definition throughChain {D P} p locs (r:Cursor D) (cont:Cursor D->ProofOf P) k:
 (forall last,advance p locs r=Some last->broken (cont last))->
 broken (chain p locs r cont k).
Proof.
 revert r k. induction locs as [|site rest IH];intros r k H.
 - exact (H _ eq_refl).
 - cbn [chain]. apply throughGuard. intro E. apply IH.
   cbn [advance] in H. unfold nextCursor.
   destruct (segment p site r);[exact H|discriminate].
Defined.

Definition differentOperands {D} vm expr (dec:forall a b:D,{a=b}+{a<>b}) (d:D) obs
 (wrong:~(d=frozen obs /\ d=inspected obs)):
 broken (reduceEquality vm expr dec d obs).
Proof.
 unfold reduceEquality,relay.
 destruct (dec d (frozen obs)) as [H|N].
 - apply branchRight. apply branchLeft. apply explain.
   intro K. apply wrong;split;congruence.
 - apply branchLeft. now apply explain.
Defined.

Definition pairFailure {D} vm sch (dec:forall a b:D,{a=b}+{a<>b}) d (r:Run D)
 (wrong:forall atCall l h,advance vm (prefix sch) (start r)=Some atCall->
           readBinding vm sch atCall=Some (l,h)-> ~(d=l /\ d=h)):
 broken (proofPlan vm sch D dec d r).
Proof.
 unfold proofPlan. apply throughChain. intros atCall A. apply throughGuard.
 destruct (readBinding _ _ _) as [[l h]|] eqn:R;[|discriminate].
 intros _. apply throughChain. intros last F.
 repeat apply witnessGuard. apply differentOperands.
 intro E. apply (wrong atCall l h A R). destruct E as [L H].
 split;[now injection L|now injection H].
Defined.

Definition sameOperands p d :=
 match comparisons p with
 | (l,h)::[]=>andb (same wire_dec d (bytes l)) (same wire_dec d (bytes h))
 | _=>false end.
Definition operand_failure abi config ids
 (fixed:fixedSource (measuredImage config) (measuredPlan config) abi ByteString wire_dec ids)
 p d e (bad:sameOperands p d=false):
 {k:nat|membership (measuredImage config) (measuredPlan config) abi config ids d e p k}.
Proof.
 destruct (selectMonitor abi config e p) as [o|] eqn:Obs.
 - pose (a:=project abi (attach abi config e p)).
   assert (Fail:broken (sourceProof (measuredImage config) (measuredPlan config)
                                   abi ByteString wire_dec d a)).
   { unfold sourceProof,requireEvidence. apply witnessThrough,witnessThrough.
     unfold extend,chainProof,relay. apply branchLeft,branchLeft,branchLeft.
     apply pairFailure. intros atCall l h A R [L H].
     unfold selectMonitor in Obs. destruct (pair p abi config) as [[w r]|];[|discriminate].
     destruct (partsAgree _ _ _ _ _ _) eqn:T;[|discriminate].
     apply andb_proj in T.
     destruct (call_values _ _ _ _ (proj2 T)) as [left [right [c [C [U B]]]]].
     unfold a in A. rewrite (proj2 (proj2 (independent _ _ _ _))) in A.
     rewrite U in A. inversion A;subst atCall. rewrite B in R;injection R as X Y.
     unfold sameOperands in bad. rewrite C in bad. unfold same in bad.
     destruct (wire_dec d (bytes left)), (wire_dec d (bytes right));cbn [andb] in bad;congruence. }
   destruct Fail as [k V]. exists k. split;[rewrite <-(fixed d a);now apply found|].
   destruct V as [Q [M B]]. intro K;exact (B (K Q M)).
 - exact (missing _ _ _ _ _ fixed d p e Obs).
Defined.
Print Assumptions operand_failure.
