Require Export Operands.
Definition sameCuts p d :=
 match snapshots p with
 | a::b::[]=>andb (same wire_dec d (bytes a)) (same wire_dec d (bytes b))
 | _=>false end.
Lemma cut_values vm plan r p d:
 independentCuts vm plan r p->Some d=Replay.output vm plan ByteString wire_dec d r->
 sameCuts p d=true.
Proof.
 intros [l [h [i [w [z [C [_ [E [_ [_ [_ [S Y]]]]]]]]]]]].
 unfold Replay.output,encode,matchInput. rewrite S. unfold sameCuts. rewrite C.
 unfold same. destruct (wire_dec d (bytes l));[|discriminate].
 rewrite E,Y. injection 1 as H. destruct (wire_dec d (bytes h));[reflexivity|contradiction].
Qed.
(* A measured difference at an earlier or later read must propagate to
   the same proof plan. No new identifier, success premise or rejection
   branch is introduced in the application. *)
Definition cut_failure abi config ids
 (fixed:fixedSource (measuredImage config) (measuredPlan config) abi ByteString wire_dec ids)
 p d e (bad:sameCuts p d=false):
 {k:nat|membership (measuredImage config) (measuredPlan config) abi config ids d e p k}.
Proof.
 destruct (selectMonitor abi config e p) as [o|] eqn:Obs.
 2:{exact (missing _ _ _ _ _ fixed d p e Obs). }
 pose (a:=project abi (attach abi config e p)).
 assert (Fail:broken (sourceProof (measuredImage config) (measuredPlan config)
                                   abi ByteString wire_dec d a)).
 { unfold sourceProof,requireEvidence. apply witnessThrough,witnessThrough.
   unfold extend,chainProof,relay. apply branchLeft,branchLeft,branchLeft.
   apply explain. intro X.
   unfold selectMonitor in Obs. destruct (pair p abi config) as [[w r]|];[|discriminate].
   destruct (partsAgree _ _ _ _ _ _) eqn:T;[|discriminate].
   pose proof (exact_cuts _ _ _ _ (proj1 (andb_proj _ _ (proj1 (andb_proj _ _ T))))) as K.
   unfold a in X. rewrite (proj2 (proj2 (independent _ _ _ _))) in X.
   pose proof (cut_values _ _ _ _ _ K X). congruence. }
 destruct Fail as [k V]. exists k. split;[rewrite <-(fixed d a);now apply found|].
 destruct V as [Q [M B]]. intro K;exact (B (K Q M)).
Defined.

(* Decidable projection. Neither the origin nor any hidden state of a
   completion must be picked to check a discrepancy on the raw fields. *)
Definition verdict abi sites p :=
 match pair p abi sites with
 | None=>None
 | Some (w,r)=>Some
    (andb (andb (sameOperands p (bytes (entry_ w))) (sameCuts p (bytes (entry_ w)))) (andb (bindValue wire_dec (unpack (Some (exit_ w))) (unpack (Some (entry_ r))))
          (same (option_dec wire_dec) (unpack (Some (exit_ r))) (Some (bytes (entry_ w))))))
 end.
Definition checkedPacket abi sites p :Prop :=
 match pair p abi sites with
 | None=>False
 | Some (w,r)=>sameOperands p (bytes (entry_ w))=true /\ sameCuts p (bytes (entry_ w))=true /\
                 bindValue wire_dec (unpack (Some (exit_ w))) (unpack (Some (entry_ r)))=true /\
                 unpack (Some (exit_ r))=Some (bytes (entry_ w))
 end.
Lemma acceptedPacket abi sites p:verdict abi sites p=Some true <->checkedPacket abi sites p.
Proof.
 unfold verdict,checkedPacket,same. destruct (pair p abi sites) as [[w r]|].
 - destruct (sameOperands _ _),(sameCuts _ _),(bindValue _ _ _),(option_dec _ _ _);cbn [andb];split;intuition congruence.
 - split;intro H;[discriminate|contradiction].
Qed.
Section Dispatch.
Variable abi:Ports.
Variable sites:Sites.
Let vm:=measuredImage sites.
Let plan:=measuredPlan sites.
Variable ids:list nat.
Variable fixed:fixedSource vm plan abi ByteString wire_dec ids.
Definition diagnosed p :=
 match pair p abi sites with
 | None=>forall d e,{k:nat|membership vm plan abi sites ids d e p k}
 | Some (w,_)=>forall e,{k:nat|membership vm plan abi sites ids (bytes (entry_ w)) e p k}
 end.
Definition decidePacket p (bad:verdict abi sites p<>Some true):diagnosed p.
Proof.
 unfold diagnosed. unfold verdict,same in bad.
 destruct (pair p abi sites) as [[w r]|] eqn:J.
 - destruct (sameOperands p (bytes (entry_ w))) eqn:A.
   2:{ intro e. exact (operand_failure _ _ _ fixed p _ e A). }
   destruct (sameCuts p (bytes (entry_ w))) eqn:Y.
   2:{ intro e. exact (cut_failure _ _ _ fixed p _ e Y). }
   apply (violation _ _ _ _ _ fixed).
   unfold condition. rewrite J. split;[reflexivity|].
   destruct (bindValue _ _ _);[right|left;reflexivity].
   destruct (option_dec _ _ _);[exfalso;apply bad;reflexivity|assumption].
 - intro d. apply (violation _ _ _ _ _ fixed). unfold condition. now rewrite J.
Defined.
End Dispatch.
Print Assumptions decidePacket.
Print Assumptions acceptedPacket.
