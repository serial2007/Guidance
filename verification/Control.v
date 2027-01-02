(* Check non-vacuity of the verifier before using its successful return.
   The control abstraction forgets values and permits both branches.
   Unknown instructions, recursion past the budget and handlers not modelled
   here give "possible". Only an exhaustive negative result is evidence. *)
Require Export Boundary.
Local Open Scope uint63_scope.
Module Progress.
Definition Calls:Type:=list (Id*Id).
Definition frames (s:State):Calls:=map (fun k=>(normal k,unwind k)) (stack s).
Fixpoint outside (ks:Calls) :=
 match ks with []=>true|(_,z)::rest=>if I.eqb z 0 then outside rest else false end.
Definition ordinary op:=
 match op with
 | Op_alloca|Op_start_life|Op_end_life|Op_tls|Op_load|Op_store|Op_getelementptr
 | Op_trunc|Op_zext|Op_sext|Op_inttoptr|Op_ptrtoint
 | Op_add|Op_sub|Op_mul|Op_sdiv|Op_udiv|Op_srem|Op_urem|Op_and|Op_or|Op_xor
 | Op_shl|Op_ashr|Op_lshr|Op_cmp_eq|Op_cmp_ne|Op_cmp_slt|Op_cmp_sle|Op_cmp_sgt|Op_cmp_sge
 | Op_cmp_ult|Op_cmp_ule|Op_cmp_ugt|Op_cmp_uge=>true
 | _=>false end.
Definition edges (k:Id->Calls->bool) here context_ i:=
 match opcode i with
 | Op_suspend|Op_invalid|Op_trap|Op_unreachable=>false
 | Op_call|Op_invoke=>k (x i) ((y i,z i)::context_)
 | Op_ret=>match context_ with []=>true|(n,_)::tail=>k n tail end
 | Op_br=>match args i with []=>k (x i) context_ | _=>orb (k (x i) context_) (k (y i) context_) end
 | Op_qt|Op_library=>if andb (I.eqb (z i) 0) (outside context_) then k (y i) context_ else true
 | tag=>if ordinary tag then k (I.add here 1) context_ else true
 end.
Fixpoint possible (p:Program) fuel here context_ :=
 match fuel with
 | O=>true
 | S n=>match fetch p here with None=>false|Some i=>edges (possible p n) here context_ i end
 end.
Definition allowed (k:Id->Calls->bool) (r:Result) :=
 match r with Next t=>k (pc t) (frames t)=true|Finish _=>True|Unresolved=>False end.
Lemma escaped k ex g h ks:
 outside (map (fun c=>(normal c,unwind c)) ks)=true->
 ~allowed k (propagate ex g h ks).
Proof.
 revert h. induction ks;intro h;[cbn;tauto|].
 cbn [map outside propagate]. destruct (I.eqb (unwind a) 0);[apply IHks|discriminate].
Qed.
Lemma interface_step k s i d xs r:abiEffect s i d xs r->allowed k r->
 (opcode i=Op_qt \/ opcode i=Op_library)->edges k (pc s) (frames s) i=true.
Proof.
 intros T A Q. unfold edges. destruct Q as [K|K];rewrite K.
 all:destruct (I.eqb (z i) 0) eqn:Z;[|reflexivity].
 all:cbn [andb];destruct (outside (frames s)) eqn:E;[|reflexivity].
 all:destruct T;[exact A|unfold thrownResult in A;rewrite Z in A;exfalso;exact (escaped _ _ _ _ _ E A)].
Qed.
Lemma straight k p s i:ordinary (opcode i)=true->
 allowed k (dispatch p s i)->k (I.add (pc s) 1) (frames s)=true.
Proof.
 unfold dispatch. cbv zeta.
 destruct (opcode i);cbn [ordinary];try discriminate;intros _ H;
 repeat first [exact H|exact (False_rect _ H)|
   match type of H with
   | allowed _ (match ?d with _=>_ end)=>destruct d
   end].
Qed.
Lemma dispatch_edge k p s i:(opcode i<>Op_qt /\ opcode i<>Op_library)->allowed k (dispatch p s i)->edges k (pc s) (frames s) i=true.
Proof.
 intros [NotQt NotLib] H. destruct (ordinary (opcode i)) eqn:O.
 - pose proof (straight _ _ _ _ O H) as C.
   unfold edges. destruct (opcode i);try discriminate;exact C.
 - unfold edges. unfold dispatch in H. cbv zeta in H.
   destruct (opcode i);try discriminate;try congruence;try reflexivity;try (exact (False_rect _ H)).
   all:try solve [unfold call in H;destruct (arguments _ _ _ _);[exact H|exact (False_rect _ H)]].
   + destruct (args i) as [|a [|b [|c rest]]];try exact (False_rect _ H).
     * unfold frames,returnTo in *. destruct (stack s);[reflexivity|exact H].
     * destruct (operand _ _ _) as [v|];[|exact (False_rect _ H)].
       unfold frames,returnTo in *. destruct (stack s);[reflexivity|exact H].
     * destruct (scalar _ _ a);try exact (False_rect _ H). destruct (scalar _ _ b);exact (False_rect _ H).
   + destruct (args i) as [|a [|b [|c rest]]];try exact (False_rect _ H);try exact H.
     * destruct (scalar _ _ a) as [v|];[|exact (False_rect _ H)].
       destruct (nonzero v).
       -- change (k (x i) (frames s)=true) in H. now rewrite H.
       -- change (k (y i) (frames s)=true) in H. rewrite H. destruct (k (x i) (frames s));reflexivity.
     * destruct (scalar _ _ a);try exact (False_rect _ H). destruct (scalar _ _ b);exact (False_rect _ H).
Qed.
Lemma edge k p s i r:outcomes p s i r->allowed k r->edges k (pc s) (frames s) i=true.
Proof.
 unfold outcomes.
 destruct (opcode i) eqn:Op; intros H A.
 all:try solve [apply (dispatch_edge _ p);[split;congruence|now rewrite H]].
 all:try solve [apply (dispatch_edge _ p);[split;congruence|rewrite (compare_semantics s i Op);now rewrite H]].
 all:try solve [apply (dispatch_edge _ p);[split;congruence|rewrite (proj2 (local_exact p s i _ Op) H);assumption]].
 all:try solve [apply (dispatch_edge _ p);[split;congruence|rewrite (proj2 (number_exact p s i _ Op) H);assumption]].
 all:try solve [apply (dispatch_edge _ p);[split;congruence|rewrite (proj2 (integer_exact p s i _ Op) H);assumption]].
 all:try solve [apply (dispatch_edge _ p);[split;congruence|rewrite (proj2 (record_exact p s i _ Op) H);assumption]].
 all:try solve [apply (dispatch_edge _ p);[split;congruence|rewrite (proj2 (catch_exact p s i _ Op) H);assumption]].
 all:try solve [apply (dispatch_edge _ p);[split;congruence|rewrite (proj2 (narrow_exact p s i _ Op) H);assumption]].
 all:destruct (args i) as [|d xs];[subst;contradiction|].
 all:destruct (argumentsValid s xs);[|subst;contradiction].
 all:apply (interface_step _ _ _ _ _ _ H A);auto.
Qed.
Lemma edge_step p s r k: transition p s r->allowed k r->
 match fetch p (pc s) with
 | None=>false
 | Some op=>edges k (pc s) (frames s) op end=true.
Proof.
 unfold transition. destruct (fetch p _) as [i|].
 - exact (edge k p s i r).
 - intro E. rewrite <-E. contradiction.
Qed.
Theorem allows p s b:evaluates p s b->forall fuel, possible p fuel (pc s) (frames s)=true.
Proof.
 intro H. induction H;intros [|n];try reflexivity.
 - exact (edge_step _ _ _ (possible p n) H I).
 - exact (edge_step _ _ _ (possible p n) H (IHevaluates n)).
Qed.
Definition initialProgress p n:=possible p n 0 [].
Lemma initial_live p input b:evaluates p (initial input) b->forall n,initialProgress p n=true.
Proof. exact (allows p (initial input) b). Qed.
End Progress.
