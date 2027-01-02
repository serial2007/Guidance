Require Export Capture.
(* Decidable projection. Neither the origin nor any hidden state of a
   completion must be picked to check a discrepancy on the raw fields. *)
Definition verdict abi sites p :=
 match pair p abi sites with
 | None=>None
 | Some (w,r)=>Some
    (andb (bindValue wire_dec (unpack (Some (exit_ w))) (unpack (Some (entry_ r))))
          (same (option_dec wire_dec) (unpack (Some (exit_ r))) (Some (bytes (entry_ w)))))
 end.
Definition checkedPacket abi sites p :Prop :=
 match pair p abi sites with
 | None=>False
 | Some (w,r)=>bindValue wire_dec (unpack (Some (exit_ w))) (unpack (Some (entry_ r)))=true /\
                 unpack (Some (exit_ r))=Some (bytes (entry_ w))
 end.
Lemma acceptedPacket abi sites p:verdict abi sites p=Some true <->checkedPacket abi sites p.
Proof.
 unfold verdict,checkedPacket,same. destruct (pair p abi sites) as [[w r]|].
 - destruct (bindValue _ _ _),(option_dec _ _ _);cbn [andb];split;intuition congruence.
 - split;intro H;[discriminate|contradiction].
Qed.
Section Dispatch.
Variable vm:Program.
Variable plan:Schedule.
Variable abi:Ports.
Variable sites:Sites.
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
 - apply (violation _ _ _ _ _ fixed).
   unfold condition. rewrite J. split;[reflexivity|].
   destruct (bindValue _ _ _);[right|left;reflexivity].
   destruct (option_dec _ _ _);[exfalso;apply bad;reflexivity|assumption].
 - intro d. apply (violation _ _ _ _ _ fixed). unfold condition. now rewrite J.
Defined.
End Dispatch.
Print Assumptions decidePacket.
Print Assumptions acceptedPacket.
