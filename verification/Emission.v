(* Correspondence of the source loop's nested calls with the normal
   continuations of the specialized bitcode. Exceptional behavior remains
   in the execution obligations, including all unwind successors. *)
Require Export Boundary.
Local Open Scope uint63_scope.

Record Transfer:=transfer {producer:Id; consumer:Id; fromArg:nat; intoArg:nat}.
Record Fork:=fork { probe:Id; predicate:Id; splitPC:Id; mergePC:Id; yes:Transfer; no:Transfer }.
Fixpoint operandNumber (args:list Arg) k:option Arg:=
 match args,k with [] , _=>None|v::_,O=>Some v|_::t,S n=>operandNumber t n end.
Definition register (a:Arg):=I.eqb (kind a) 0.
Definition directCall i:=match opcode i with Op_call|Op_invoke=>true|_=>false end.
Definition successorOf i loc:option Id:=
 match opcode i with
 | Op_call|Op_invoke|Op_qt=>Some (y i)
 | Op_br=>match args i with []=>Some (x i)|_=>None end
 | Op_indirect|Op_ret|Op_switch|Op_resume|Op_landingpad|Op_invalid
 | Op_trap|Op_unreachable|Op_suspend=>None
 | _=>Some (I.add loc 1) end.
Definition involved f i :=
 let hit:=fun a=>orb (I.eqb (x i) (producer a)) (I.eqb (x i) (consumer a)) in
 andb (directCall i) (orb (hit (yes f)) (hit (no f))).
Fixpoint through (p:Program) f n loc stop:option (list Instruction):=
 if I.eqb loc stop then Some [] else
 match n with O=>None|S k=>
 match fetch p loc with None=>None|Some op=>
 match successorOf op loc with None=>None|Some next=>
 match through p f k next stop with None=>None|Some rest=>
 Some (if involved f op then op::rest else rest) end end end end.
Definition matchesProbe p f fuel :=
 match fetch p (probe f),fetch p (predicate f),fetch p (splitPC f) with
 | Some query,Some op,Some br=>
   match opcode query,opcode op,args op, opcode br,args br,
         through p f fuel (probe f) (predicate f),
         through p f fuel (predicate f) (splitPC f) with
   | Op_qt,Op_cmp_ne,a::c::[],Op_br,b::[],Some [],Some []=>
     andb (andb (register a) (I.eqb (lo a) (dst query)))
      (andb (andb (I.eqb (kind c) 1) (andb (I.eqb (lo c) 0) (I.eqb (hi c) 0)))
            (andb (register b) (I.eqb (lo b) (dst op))))
   | _,_,_,_,_,_,_=>false end
 | _,_,_=>false end.
Definition selected f present:=if present:bool then yes f else no f.
Definition route p f fuel present:option (Id*Id) :=
 if matchesProbe p f fuel then
 match fetch p (splitPC f) with
 | Some i=>let start:=if present:bool then x i else y i in
    let arm:=selected f present in
    match through p f fuel start (mergePC f) with
    | Some (make::send::[])=>
       match operandNumber (args make) (fromArg arm),operandNumber (args send) (intoArg arm) with
       | Some src,Some tgt=>
         if andb (andb (register src) (register tgt)) (I.eqb (lo src) (lo tgt))
         then Some (x make,x send) else None
       | _,_=>None end
    | _=>None end
 | _=>None end else None.
Definition expected f present :=
 let arm:=selected f present in Some (producer arm,consumer arm).
Lemma ordered_emission p f n:
 route p f n true=expected f true ->
 route p f n false=expected f false ->
 forall visits,map (route p f n) visits=map (expected f) visits.
Proof.
 intros Y N visits. induction visits as [|[|] visits IH];cbn [map];
  [reflexivity|now rewrite Y,IH|now rewrite N,IH].
Qed.
