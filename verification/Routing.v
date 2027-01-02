(* SSA value flow. Paths come from def-use edges of the linked application.
   Calls carry the selected argument through the real frame constructor,
   conversions use the source and destination widths of the instruction. *)
Require Export Emission.
Record Hop:=hop {herePC:Id; index:nat}.
Record Fanout:=fanout {invocationPC:Id; calleeStart:Id; loadSite:Id; routes:list (list Hop)}.
Module Flow.
Fixpoint slot start n:=match n with
 | O=>start | S k=>slot (I.add start 1%uint63) k end.
Fixpoint item {A:Type} (xs:list A) n:option A:=
 match xs,n with [] ,_=>None | x::_,O=>Some x | _::xs,S k=>item xs k end.
Lemma supplied g rs xs:forall n a v pos args_,
 operandNumber xs n=Some a->
 operand g rs a=Some v->
 arguments g rs xs pos=Some args_->
 item args_ n=Some (slot pos n,v).
Proof.
 induction xs as [|b t IH];intros [|n] a v pos args_ A V K;try discriminate;
 cbn [arguments] in K;destruct (operand g rs b) as [w|] eqn:W;[|discriminate| |discriminate];
 destruct (arguments _ _ _ _) eqn:B;try discriminate;injection K as <-.
 - injection A as <-. rewrite V in W. injection W as ->. reflexivity.
 - exact (IH _ _ _ _ _ A V B).
Qed.
Definition readValue a v:=
 if defined v then Some (wrap (bits a) (raw v)) else None.
Definition cast a v i:=
 option_map (fun z=>number (wrap (width i) z)) (readValue a v).
Lemma read_scalar s a v:
 operand (symbols s) (regs (active s)) a=Some v->
 scalar (symbols s) (regs (active s)) a=readValue a v.
Proof. unfold scalar;intros ->;reflexivity. Qed.
Definition atUse i k v (s:State):=
 match operandNumber (args i) k with
 | Some a=>operand (symbols s) (regs (active s)) a=Some v | _=>False end.
Definition transfer i n v:=
 forall s,atUse i n v s->
 match call s i with
 | Next t=>pc t=x i /\ item (regs (active t)) n=Some (slot 1%uint63 n,v)
 | Unresolved=>True
 | _=>False end.
Lemma transferred i n v:transfer i n v.
Proof.
 intros s A. unfold call,atUse in *.
 destruct (operandNumber _ _) as [a|] eqn:H;[|contradiction].
 destruct (arguments _ _ _ _) as [rs|] eqn:W;[|trivial].
 split;[reflexivity|exact (supplied _ _ _ _ _ _ _ _ H A W)].
Qed.
Definition castResult p i a v :=
 forall s,operand (symbols s) (regs (active s)) a=Some v->
 dispatch p s i=
 match cast a v i with
 | Some u=>continueAt s (assign (active s) (dst i) u) (I.add (pc s) 1%uint63) (ram s)
 | None=>Unresolved end.
Lemma converted p i a v:
 (opcode i=Op_zext \/ opcode i=Op_trunc)->args i=a::[]->castResult p i a v.
Proof.
 intros [O|O] A s V;unfold dispatch;cbv zeta;rewrite O,A,(read_scalar _ _ _ V);
 unfold cast;destruct (readValue a v);reflexivity.
Qed.
Definition selected p i a v b:=
 forall s,operand (symbols s) (regs (active s)) a=Some v->
 dispatch p s i=jump s (block i) (if b:bool then x i else y i).
Lemma selected_branch p i a v z:
 opcode i=Op_br->args i=a::[]->readValue a v=Some z->
 selected p i a v (nonzero z).
Proof.
 intros O A T s V. unfold dispatch;cbv zeta. now rewrite O,A,(read_scalar _ _ _ V),T.
Qed.
Definition reads a reg:=andb (register a) (I.eqb (lo a) reg).
Definition recordedCast p at_ a v:=
 forall D s (ev:Step D),pc s=at_->agrees p s ev->
 operand (symbols s) (regs (active s)) a=Some v->
 control ev=option_map (fun z=>(small (bits a),z)) (readValue a v).
Lemma actualConversion p at_ i a v:
 fetch p at_=Some i->args i=a::[]->booleanConversion i a=true->
 recordedCast p at_ a v.
Proof.
 intros F A C D s ev PC [_ [E _]] V. rewrite E.
 unfold operandObserved. rewrite PC,F,A.
 pose proof C as K. unfold booleanConversion in K. destruct (opcode i);try discriminate;
 rewrite C,(read_scalar _ _ _ V);reflexivity.
Qed.
Fixpoint follow p route reg v:option bool:=
 match route with
 | []=>None
 | h::tail=>match fetch p (herePC h) with
   | None=>None
   | Some i=>match operandNumber (args i) (index h) with
     | None=>None
     | Some a=>if reads a reg then
       if directCall i then follow p tail (slot 1%uint63 (index h)) v
       else match args i with
        | first::[]=>
          if booleanConversion i first then match cast first v i with
             | Some w=>follow p tail (dst i) w|None=>None end
          else match opcode i,tail with
           | Op_br,[]=>option_map nonzero (readValue first v)
           | _,_=>None end
        | _=>None end else None end end end.
(* No filtering by a predicted control bit or by a successful child
   comparison. An unresolved actual transfer remains a trace failure. *)
Inductive Delivered (p:Program) (b:bool):list Hop->Id->Value->Prop:=
 | sink h i r v a:
   fetch p (herePC h)=Some i->args i=a::[]->opcode i=Op_br->
   reads a r=true->selected p i a v b->Delivered p b (h::[]) r v
 | extendCall h i r v a tail:
   fetch p (herePC h)=Some i->directCall i=true->
   operandNumber (args i) (index h)=Some a->reads a r=true->
   transfer i (index h) v->
   Delivered p b tail (slot 1%uint63 (index h)) v->Delivered p b (h::tail) r v
 | extendCast h i r v a w tail:
   fetch p (herePC h)=Some i->args i=a::[]->reads a r=true->
   cast a v i=Some w->castResult p i a v->recordedCast p (herePC h) a v->
   Delivered p b tail (dst i) w->Delivered p b (h::tail) r v.
Theorem derived_flow p xs b:forall r v,
 follow p xs r v=Some b->Delivered p b xs r v.
Proof.
 induction xs as [|h t IH];intros r v E;[discriminate|].
 cbn [follow] in E. destruct (fetch _ _) as [i|] eqn:F;[|discriminate].
 destruct (operandNumber _ _) as [a|] eqn:A;[|discriminate].
 destruct (reads _ _) eqn:R;[|discriminate].
 destruct (directCall _) eqn:D.
 { eapply extendCall;[exact F|exact D|exact A|exact R|apply transferred|exact (IH _ _ E)]. }
 destruct (args i) as [|f [|x tail]] eqn:J;try discriminate.
 assert (a=f) by (destruct (index h) as [|[|n]];cbn [operandNumber] in A;congruence). subst a.
 destruct (booleanConversion i f) eqn:C.
 - destruct (cast _ _ _) as [w|] eqn:W;[|discriminate].
   eapply extendCast;[exact F|exact J|exact R|exact W|apply converted|exact (actualConversion p _ _ _ _ F J C)|apply IH;exact E].
   + unfold booleanConversion in C. destruct (opcode i);intuition discriminate.
   + exact J.
 - destruct (opcode i) eqn:O;try discriminate. destruct t;[|discriminate].
   destruct (readValue _ _) eqn:B;[|discriminate]. injection E as <-.
   eapply sink;[exact F|exact J|exact O|exact R|]. exact (selected_branch _ _ _ _ _ O J B).
Qed.
End Flow.

(* A nonempty set of paths must agree, including the first path.
   No literal default for an unbound or incomplete use. *)
Fixpoint unanimous p paths reg v:option bool:=
 match paths with
 | []=>None
 | path::tail=>match Flow.follow p path reg v with
   | Some b=>match tail with
     | []=>Some b
     | _=>match unanimous p tail reg v with
       | None=>None
       | Some c=>if (if b then c else negb c) then Some b else None end end
   | None=>None end end.
Lemma every_path p paths reg v b:unanimous p paths reg v=Some b->
 forall path,member path paths->Flow.Delivered p b path reg v.
Proof.
 induction paths as [|head t IH];[discriminate|].
 cbn [unanimous]. destruct (Flow.follow p head reg v) as [r|] eqn:F;[|discriminate].
 destruct t as [|h t].
 - injection 1 as <-. intros x [->|N];[now apply Flow.derived_flow|contradiction].
 - destruct (unanimous _ _ _ _) as [q|] eqn:Q;[|discriminate].
   destruct r,q;cbn;try discriminate;injection 1 as <-;intros x [->|N];
     first [apply Flow.derived_flow;exact F|apply IH;auto].
Qed.
Definition flowInput p m:=
 match fetch p (invocationPC m),fetch p (loadSite m) with
 | Some i,Some load=>if andb (directCall i) (I.eqb (x i) (calleeStart m)) then
    match opcode load with Op_load=>Some (dst load)|_=>None end
    else None
 | _,_=>None end.
Definition routed p m b:=
 match flowInput p m with
 | Some id=>unanimous p (routes m) id (number (bit b))
 | None=>None end.
Definition reachesAll p m b:=
 exists id,flowInput p m=Some id /\
 forall path,member path (routes m)->Flow.Delivered p b path id (number (bit b)).
Lemma routes_exact p m b:routed p m b=Some b->reachesAll p m b.
Proof.
 unfold routed,reachesAll. destruct (flowInput _ _) as [id|];[|discriminate].
 intro E. exists id. split;[reflexivity|]. exact (every_path _ _ _ _ _ E).
Qed.
