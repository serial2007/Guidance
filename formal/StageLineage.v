(* The exact receipts installed by Edit::stageProposal determine the
   rank lookup in reconcileOwners. Equality of old and new strings would
   not suffice, since a replacement can have the same visible spelling. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Native NativeEdit Rendering StringEditor
 Rank Balance Selection Restriction Damage IndexedRows Pieces Reload Proposal
 GrantProgram Lifetime SourceCallProgram SourceCall WriteState WriteExec WriteCommit WriteStage.

Definition realizes old b (p:Plan) :=
 before p=old /\ after p=output b /\ instructions 0 0 p=changes b.
Definition witnessed old b:=exists p,realizes old b p.

Theorem multiple capacity old proposal gs ds b :
 multiStage capacity old proposal gs ds=Some b ->witnessed old b.
Proof.
 unfold multiStage. destruct (andb _ _);[|discriminate].
 destruct (stageRanges _ _ _ _ _ _ _) as [value|] eqn:H;[|discriminate].
 destruct (privatePieces _ _ _ _ _ _) as [tree|];[|discriminate].
 intro E. injection E as <-.
 destruct (@extract_partition old proposal _ ds 0 0 [] value H) as [p [B [A [_ [_ R]]]]].
 exists p. split;[exact B|]. split;[|exact R]. rewrite A.
 symmetry. exact (proj1 (@one_authority _ _ _ _ _ H)).
Qed.

Lemma one_delta old a n payload :
 Nat.leb a (length old)=true ->Nat.leb n (length old-a)=true ->
 let plan:=Change (firstn a old) (selected old a n) payload (Tail (skipn (a+n) old)) in
 before plan=old /\ after plan=splice old a n payload /\
 instructions 0 0 plan=[Some (a,a,n,length payload)].
Proof.
 intros A N plan. unfold plan. cbn [before after instructions].
 rewrite (keep_length _ _ A),(selected_size _ _ _ (add_within _ _ _ A N)).
 split;[now rewrite <-concat_skipn,take_drop|]. split;reflexivity.
Qed.
Lemma single capacity old proposal g b :
 singleStage capacity old proposal g=Some b ->witnessed old b.
Proof.
 unfold singleStage.
 destruct (proposeOne _ _ _ _) as [result|] eqn:S;[|discriminate].
 destruct (pieceAllowed _ _ _ _ _) eqn:P;[|discriminate].
 intro E. injection E as <-.
 destruct (@single_agreement _ _ _ _ _ S) as [-> Z].
 cbn [pieceAllowed orb] in P.
 destruct (Nat.ltb (length old) (lo g)) eqn:X;[discriminate|].
 destruct (Nat.ltb (length old-lo g) (hi g-lo g)) eqn:Y;[discriminate|].
 pose proof (one_delta old _ _ (middleValue old proposal (lo g) (hi g))
             (less_true _ _ X) (less_true _ _ Y)) as [B [A R]].
 rewrite Z in A. eexists. split;[exact B|]. split;[exact A|exact R].
Qed.

Theorem stage capacity tx mapped n gs ranges diff proposal b :
 doStage capacity tx mapped n gs ranges diff proposal=Some b ->
 witnessed (content (WriteState.basis tx)) b.
Proof.
 unfold doStage,stageProposal,sameUnits.
 destruct (orb _ _);[discriminate|]. cbn [negb andb].
 destruct (sameText _ _) as [E|].
 - destruct (valid tx);[|discriminate]. intro Q. injection Q as <-.
   exists (Tail (content (WriteState.basis tx))). repeat split.
 - destruct (orb _ _);[discriminate|].
   destruct (Nat.ltb _ _);[apply multiple|].
   destruct gs as [|g [|h t]];[apply multiple|apply single|apply multiple].
Qed.
Print Assumptions stage.
