(* Residual calculus. A formula is kept with its address in the proof
   tree. The address is not an instruction address. A proof of a closed
   child removes it; splitting distributes the actual hypotheses. *)
Require Export Contracts.

Definition Formula := (nat * Prop)%type.
Fixpoint member {A:Type} (x:A) (xs:list A) : Prop :=
 match xs with []=>False | h::t=>x=h \/ member x t end.
Definition satisfies (fs:list Formula) :=
 forall k P,member (k,P) fs -> P.
Definition failed (fs:list Formula) k :=
 exists P,member (k,P) fs /\ ~P.

(* Decisions are carried by the residual derivation. A negative result
   names a formula in the very same frontier. A positive result provides
   every obligation, including guards, without an extra premise. *)
Inductive Checked (fs:list Formula):Type:=
 | cleared (ok:satisfies fs)
 | located (k:nat) (bad:failed fs k).
Arguments cleared {fs}.
Arguments located {fs}.
Definition decideLeaf k P (d:{P}+{~P}):Checked ((k,P)::[]).
Proof.
 destruct d as [Y|N].
 - apply cleared. intros i Q [E|E];[now injection E as -> ->|contradiction].
 - apply (located k). exists P. split;[now left|exact N].
Defined.
Definition decideBool (a b:bool):{a=b}+{a<>b}.
Proof. decide equality. Defined.

Record ProofOf (P:Prop) := proof {
 frontier:list Formula;
 discharge:satisfies frontier -> P;
 explain:~P -> {k:nat|failed frontier k};
 inspect:Checked frontier
}.
Arguments proof {P}.
Arguments inspect {P}.
Arguments frontier {P}.
Arguments discharge {P}.
Arguments explain {P}.

Definition pending (k:nat) (P:Prop) (d:{P}+{~P}) : ProofOf P.
Proof.
 refine (proof ((k,P)::[]) _ _ (decideLeaf k P d)).
 - intro H. apply (H k);now left.
 - intros H. exists k,P. split;[now left|exact H].
Defined.
Definition solved {P:Prop} (p:P) : ProofOf P.
Proof.
 refine (proof [] (fun _=>p) _ _);[intro N;contradiction|].
 apply cleared. intros k Q H;contradiction.
Defined.
Lemma union {A:Type} (x:A) l r:
 member x (l++r) <-> member x l \/ member x r.
Proof.
 induction l;cbn;[tauto|]. destruct IHl;tauto.
Qed.
Definition appendChecked l r (a:Checked l) (b:Checked r):Checked (l++r).
Proof.
 destruct a as [L|k B].
 - destruct b as [R|k B].
   + apply cleared. intros k P U. apply union in U. destruct U;[eapply L|eapply R];eassumption.
   + apply (located k). destruct B as [Q [M F]]. exists Q. split;[apply union;now right|exact F].
 - apply (located k). destruct B as [Q [M F]]. exists Q. split;[apply union;now left|exact F].
Defined.
Definition combine {A B C:Prop} (l:ProofOf A) (r:ProofOf B)
 (forward:A->B->C) (backward:~C-> {~A}+{~B}) : ProofOf C.
Proof.
 refine (proof (frontier l++frontier r) _ _ (appendChecked _ _ (inspect l) (inspect r))).
 - intro H. apply forward.
   + apply (discharge l). intros k P M. apply (H k),union. now left.
   + apply (discharge r). intros k P M. apply (H k),union. now right.
 - intro H. destruct (backward H) as [L|R].
   + destruct (explain l L) as [k K]. exists k. destruct K as [P [M N]].
     exists P. split;[apply union;now left|exact N].
   + destruct (explain r R) as [k K]. exists k. destruct K as [P [M N]].
     exists P. split;[apply union;now right|exact N].
Defined.
(* Change one side of an equality along a measured value. Deciding
   equality here only selects a witness. Neither direction assumes it. *)
Definition relay {A:Type} (dec:forall x y:A,{x=y}+{x<>y})
  {x y z:A} (l:ProofOf (x=y)) (r:ProofOf (y=z)):ProofOf (x=z).
Proof.
 refine (combine l r (fun a b=>eq_trans a b) _).
 intro H. destruct (dec x y);[right;congruence|now left].
Defined.

(* Read the actual operand at a control instruction. Missing, undefined
   and wrongly attributed observations leave definedness obligations.
   No caller supplies an answer bit. *)
Definition history:=list State.
Fixpoint selectStates (accept:State->bool) (xs:history):history:=
 match xs with
 | []=>[]
 | s::rest=>if accept s then s::selectStates accept rest else selectStates accept rest end.
Definition matchesActivation op s :=
 match stack s with
 | k::[]=>andb (I.eqb (normal k) (y op))
          (andb (I.eqb (unwind k) (z op))
           (andb (I.eqb (target k) (dst op)) (I.eqb (fromBlock k) (block op))))
 | _=>false end.
Definition directHistory p callPC xs :=
 match fetch p callPC with
 | None=>[]
 | Some op=>selectStates (matchesActivation op) xs end.
Definition visit site xs :=
 match selectStates (fun s=>I.eqb (pc s) site) xs with
 | s::[]=>Some s | _=>None end.
Definition decision (p:Program) (site:Id) (xs:history):option bool :=
 match visit site xs,fetch p site with
 | Some s,Some i=>
   match opcode i,args i with
   | Op_br,a::[] | Op_ret,a::[] | Op_select,a::_=>
     match scalar (symbols s) (regs (active s)) a with
     | Some n=>Some (nonzero n)
     | None=>None end
   | _,_=>None end
 | _,_=>None end.
(* Acyclic control expression extracted by backward SSA substitution.
   A constant path is decided immediately. No user predicates or
   format-specific constructors appear in this expression. *)
Inductive Expression :=
 | valueOf (v:bool)
 | readAtPC (loc:Id)
 | branch (loc:Id) (yes no:Expression).

Fixpoint runExpr p e xs :=
 match e with
 | valueOf b=>Some b
 | readAtPC pc=>decision p pc xs
 | branch pc yes no=>match decision p pc xs with
   | Some true=>runExpr p yes xs | Some false=>runExpr p no xs | None=>None end
 end.
(* A judgement evaluates on a single actual receipt. Quantification over
   executions occurs outside reduction; the cut cannot restrict them. *)
Definition restricted (a:bool) (P:Prop):Prop:=a=true ->P.
Definition checkedUnder a fs (result:Checked fs):
 Checked (map (fun f:Formula=>(fst f,restricted a (snd f))) fs).
Proof.
 destruct a.
 - destruct result as [H|k F].
   + apply cleared. intros k Q M.
     assert (back:exists P,Q=restricted true P /\ member (k,P) fs).
     { clear H. induction fs as [|[i p] t IH];[contradiction|].
       destruct M as [E|M];[injection E as -> ->;exists p;split;[reflexivity|now left]|].
       destruct (IH M) as [P [E V]]. exists P;split;[exact E|now right]. }
     destruct back as [P [-> B]]. intros _. exact (H _ _ B).
   + apply (located k). destruct F as [Q [M N]]. exists (restricted true Q).
     split;[|intro C;exact (N (C eq_refl))].
     clear N. induction fs as [|f t IH];[contradiction|].
     destruct M as [E|M];[subst;now left|right;now apply IH].
 - apply cleared. intros k Q M. clear result.
   induction fs as [|[i p] t IH];[contradiction|].
   destruct M as [E|M];[injection E as _ ->;intro;discriminate|now apply IH].
Defined.
Definition under (a:bool) {P:Prop} (r:ProofOf P):ProofOf (restricted a P).
Proof.
 refine (proof (map (fun f=>(fst f,restricted a (snd f))) (frontier r)) _ _
           (checkedUnder a _ (inspect r))).
 - intros H A. apply (discharge r). intros k Q M.
   apply (H k (restricted a Q));[|exact A].
   revert M. generalize (frontier r). intro fs;induction fs as [|f fs IH];cbn;[tauto|].
   intros [E|T];[subst f;now left|right;now apply IH].
 - intro H. destruct a;[|exfalso;apply H;discriminate].
   assert (N:~P) by (intro V;apply H;intro;assumption).
   destruct (explain r N) as [k K]. exists k. destruct K as [Q [M F]].
   exists (restricted true Q). split;[|intro C;exact (F (C eq_refl))].
   revert M. generalize (frontier r). intro fs;induction fs as [|f fs IH];cbn;[tauto|].
   intros [E|T];[subst f;now left|right;now apply IH].
Defined.

Definition definedBit (v:option bool) := exists b,v=Some b.
Definition takes (v:option bool) (want:bool) :=
 match v with Some b=>if b then want else negb want|None=>false end.
Definition choose (v yes no:option bool) :=
 match v with Some true=>yes|Some false=>no|None=>None end.
Definition decideDefined v:{definedBit v}+{~definedBit v}.
Proof. destruct v as [x|];[left;now exists x|right;intros [b B];discriminate]. Defined.
Definition decideYes (v:option bool):{v=Some true}+{v<>Some true}.
Proof. repeat decide equality. Defined.
Definition branching (k:nat) (v:option bool) {yes no}
 (y:ProofOf (yes=Some true)) (n:ProofOf (no=Some true)):
 ProofOf (choose v yes no=Some true).
Proof.
 refine (combine (pending k (definedBit v) (decideDefined v))
     (combine (under (takes v true) y) (under (takes v false) n) _ _ :
        ProofOf (restricted (takes v true) (yes=Some true) /\
                 restricted (takes v false) (no=Some true))) _ _).
 - intros;now split.
 - intro H. destruct v as [[|]|].
   + left. intro E. apply H. split;[exact E|intro B;discriminate].
   + right. intro E. apply H. split;[intro B;discriminate|exact E].
   + exfalso;apply H;split;intro B;discriminate.
 - destruct v as [[|]|];intros E [Y N];[now apply Y|now apply N|destruct E;discriminate].
 - destruct v as [[|]|];intro NE.
   + right. intros [Y N]. apply NE. now apply Y.
   + right. intros [Y N]. apply NE. now apply N.
   + left. intros [b E];discriminate.
Defined.

Fixpoint arity e :=
 match e with
 | valueOf true=>O
 | valueOf false | readAtPC _=>1
 | branch _ y n=>S (arity y+arity n)
 end.
Fixpoint normalize (p:Program) (e:Expression) (xs:history) (base:nat):
 ProofOf (runExpr p e xs=Some true).
Proof.
 destruct e as [[|]|site|site left right].
 - exact (solved eq_refl).
 - exact (pending base _ (decideYes _)).
 - exact (pending base _ (decideYes _)).
 - exact (branching base (decision p site xs)
     (normalize p left xs (S base)) (normalize p right xs (S base+arity left))).
Defined.
(* Reflection is checked at the arguments of the observer, independently
   of the encoder. It is never supplied as a premise to the calculus. *)
Definition decideImp {A B:Prop} (da:{A}+{~A}) (db:{B}+{~B}):{A->B}+{~(A->B)}.
Proof.
 destruct da as [a|n];[destruct db as [b|m]|];[left;auto|right;auto|left;contradiction].
Defined.
Definition reflectCheck (k:nat) (v:option bool) (P:Prop) (d:{P}+{~P}) (r:ProofOf (v=Some true)):ProofOf P.
Proof.
 refine (combine r (pending k (v=Some true->P) (decideImp (decideYes v) d)) (fun E K=>K E) _).
 intros H. destruct v as [[|]|];[right;intuition|left;discriminate|left;discriminate].
Defined.

(* Open observation semantics. In particular no equality between the
   documents at either end of a data dependency is built into the type.
   A receipt may be incomplete, or disagree with every operand. *)
Record Receipt (D:Type) := receipt {
  frozen:D; inspected:D; reopened:D; trace:history
}.
Arguments frozen {D}.
Arguments inspected {D}.
Arguments reopened {D}.
Arguments trace {D}.

Definition reduceEquality p e {D:Type} (dec:forall x y:D,{x=y}+{x<>y})
 (original:D) (a:Receipt D):ProofOf (original=reopened a) :=
 let middle:=reflectCheck (S (arity e)) (runExpr p e (trace a))
               (frozen a=inspected a) (dec _ _) (normalize p e (trace a) 1) in
 relay dec (pending 0 (original=frozen a) (dec _ _))
    (relay dec middle (pending (S (S (arity e))) (inspected a=reopened a) (dec _ _))).

Definition keys {P:Prop} (proof:ProofOf P):=map (@fst nat Prop) (frontier proof).
Lemma found {P} (r:ProofOf P) k:failed (frontier r) k -> member k (keys r).
Proof.
 unfold failed,keys. generalize (frontier r). intro fs. intros [Q [M _]].
 induction fs as [|h t IH];cbn in *;[tauto|].
 destruct M as [M|M];[subst;now left|right;now apply IH].
Qed.
Lemma named fs k P:member (k,P) fs->member k (map (@fst nat Prop) fs).
Proof.
 induction fs;cbn;[tauto|]. intros [H|H];[subst;now left|right;now apply IHfs].
Qed.
(* Retain the violating index when putting a child underneath another
   guard. This rule does not need a negation of the final goal. *)
Definition witnessUnder {P} (a:bool) (r:ProofOf P)
  (W:{k:nat|failed (frontier r) k}) (A:a=true):
  {k:nat|failed (frontier (under a r)) k}.
Proof.
 destruct W as [k H]. exists k. destruct H as [Q [M N]].
 exists (restricted a Q). split;[|intro T;exact (N (T A))].
 change (member (k,restricted a Q)
    (map (fun f:Formula=>(fst f,restricted a (snd f))) (frontier r))).
 revert M. generalize (frontier r);intro xs.
 induction xs as [|u xs IH];cbn;[tauto|].
 intros [E|T];[subst;now left|right;now apply IH].
Defined.
