(* The finite primitive index is derived from the executable term.
   If a backend changes arbitrarily outside that index no evaluation
   can tell the difference. This includes failed operations and PHIs. *)
From Corelib Require Import Lists.ListDef Numbers.BinNums.
Require Import SSA Composition.
Fixpoint support block offset code:list Site :=
 match code with
 | []=>[]
 | op::tail=>let more:=support block (S offset) tail in
   match op with Primitive _ _ _=>(block,offset)::more|_=>more end end.
Fixpoint domain (p:Program):list Site :=
 match p with []=>[]|b::t=>support (pc b) 0 (operations b)++domain t end.
Lemma accessed p b at_:member b p ->
 member at_ (support (pc b) 0 (operations b))->member at_ (domain p).
Proof.
 induction p as [|h t IH];[contradiction|]. intros [->|T] S.
 - now apply left_part.
 - now apply right_part,IH.
Qed.
Section Execution.
Context {A B:Type} (m:Machine A B) (one two:Handler m).
Definition same sites:=forall loc,member loc sites ->one loc=two loc.
Theorem unchanged block code:
 forall offset saved h regs route,same (support block offset code)->
  step m one block code offset saved h regs route=
  step m two block code offset saved h regs route.
Proof.
 induction code as [|op rest IH];intros k s h r choice H;[reflexivity|].
 destruct op as [opcode dst args|dst pairs| | | | | |];cbn [step support] in *.
 - rewrite (H (block,k) (or_introl eq_refl)).
   destruct (two _ _ _ _) as [[[mem val] rank]|];[apply IH|reflexivity].
   intros i J. apply H. now right.
 - destruct (incoming _ _);[now apply IH|reflexivity].
 - now apply IH.
 - now apply IH.
 - now apply IH.
 - now apply IH.
 - now apply IH.
 - now apply IH.
Qed.
Theorem block_local p b s:
 member b p ->same (domain p)->
 runBlock m one (pc b) (operations b) s=runBlock m two (pc b) (operations b) s.
Proof.
 intros M E. apply unchanged. intros i I. apply E. now apply (accessed p b).
Qed.
End Execution.
Print Assumptions block_local.

Theorem replay {A B:Type} p (m:Machine A B) (one two:Handler m) addr s prev origin output:
 same m one two (domain p) ->
 Flow p m one addr s prev origin output -> Flow p m two addr s prev origin output.
Proof.
 intros E H. induction H as
  [b s prev out dir M X T|b s prev dest at_ result current dir M T G F IH].
 - apply (stop _ _ _ _ _ _ _ dir M X).
   rewrite <-(block_local _ _ _ _ _ _ M E). exact T.
 - eapply jump;[exact M| |exact G|exact IH].
   rewrite <-(block_local _ _ _ _ _ _ M E). exact T.
Qed.
Theorem all_lengths {A B:Type} p (m:Machine A B) one two addr s prev origin output:
 same m one two (domain p) ->
 (Flow p m one addr s prev origin output <->Flow p m two addr s prev origin output).
Proof.
 intro H. split;apply replay;[exact H|intros i L;now rewrite (H i L)].
Qed.
Print Assumptions all_lengths.
