(* Invert a recorded normal exit without trusting a result flag.
   Acceptance is derived by execution. The recorder may be incomplete
   or contain a value for a different activation. *)
Require Export PacketVerdict Decision.
Definition acceptsWord w:=match w with
 | Some (1%nat,Z0)=>false | _=>true end.
Lemma final_word {D} p s (e:Event D):
 enact p s e=Finish true -> acceptsWord (operandObserved p s)=true.
Proof.
 unfold enact,operandObserved. destruct (fetch _ _) as [i|];[|discriminate].
 unfold perform. destruct (opcode i) eqn:E;
  try solve [destruct (args i);intros;reflexivity].
 all:unfold dispatch;cbv zeta;rewrite E.
 all:destruct (args i) as [|a xs];try discriminate;try (intros;reflexivity).
 all:try solve [lazymatch type of E with _=Op_ret=>idtac end; destruct xs;[|intros;reflexivity];
   destruct (operand _ _ _) as [v|];[|discriminate];
   unfold returnTo; destruct (stack s);[|discriminate];
   destruct (defined v);[|discriminate]; injection 1 as V;
   apply address_equal in V; rewrite V;
   destruct (I.eqb _ _);reflexivity].
 all:destruct xs as [|b [|c [|d t]]];
 repeat match goal with
 | |-context [match scalar ?a ?b ?c with _=>_ end]=>destruct (scalar a b c)
 | |-context [match operand ?a ?b ?c with _=>_ end]=>destruct (operand a b c)
 | |-context [match binaryValue ?op ?x ?y ?u ?v with _=>_ end]=>destruct (binaryValue op x y u v)
 end;discriminate.
Qed.
Definition TagWord:=(nat*option (nat*Z)*list Z)%type.
Fixpoint terminalSample (xs:list TagWord):bool:=
 match xs with
 | []=>true
 | (_,w,_)::[]=>acceptsWord w
 | _::rest=>terminalSample rest end.
Lemma final_sample {D} p s (xs:list (Step D)):synchronized p s xs true->
 terminalSample (map Capture.signature xs)=true.
Proof.
 remember true as b eqn:Y. intro H. induction H.
 - subst b. destruct H as [_ [K _]]. cbn [map Capture.signature terminalSample]. rewrite K.
   eapply final_word;eassumption.
 - specialize (IHsynchronized Y).
   destruct xs;[inversion H2|exact IHsynchronized].
Qed.
Lemma follows_segment {D} p dest (r u:Cursor D) b:
 segment p dest r=Some u->plays p (now r) (rest r) b->
 plays p (now u) (rest u) b.
Proof.
 destruct r as [s es h]. unfold segment;cbn [now rest past].
 revert s h. induction es as [|x t IH];intros s h;
 cbn [until];destruct (match stack s with []=>I.eqb (pc s) dest|_=>false end);
 try (intro E;injection E as <-;auto;fail);try discriminate.
 destruct (enact p s x) as [z| |] eqn:Step;try discriminate.
 intros E V. inversion V;subst;try congruence. eapply IH;[exact E|congruence].
Qed.
Lemma follows {D} p xs (r u:Cursor D) b:
 advance p xs r=Some u->plays p (now r) (rest r) b->
 plays p (now u) (rest u) b.
Proof.
 revert r. induction xs as [|x more IH];intros r;[injection 1 as <-;auto|].
 cbn [advance]. destruct (segment p x r) as [s|] eqn:W;[|discriminate].
 intros E V. apply (IH _ E). exact (follows_segment _ _ _ _ _ W V).
Qed.
Lemma full_signal {D} p plan (a:InvocationPair D) c u:
 syncPoint p a=None->
 advance p (prefix plan) (start (receiptOf a))=Some c->
 advance p (suffix plan) c=Some u->
 sameBit (finish p u) (runExpr p (cone plan) (directHistory p (pc (now c)) (past u)))=true->
 runExpr p (cone plan) (directHistory p (pc (now c)) (past u))=Some true->
 terminalSample (map Capture.signature (chronology a))=true.
Proof.
 intros H L R K Y. rewrite Y in K.
 unfold syncPoint in H. destruct (lockstep _ _ _ _ H) as [b Sync].
 pose proof (synchronized_path _ _ _ _ Sync) as V.
 pose proof (follows _ _ _ _ b R (follows _ _ _ _ b L V)) as T.
 unfold finish in K. destruct (rest u) as [|ev [|next t]];try discriminate.
 destruct (enact p (now u) ev) as [|[|]|] eqn:A;try discriminate.
 inversion T;subst;try match goal with M:plays _ _ [] _|-_=>inversion M end.
 assert (b=true) by congruence. subst b. exact (final_sample _ _ _ Sync).
Qed.

(* These are projections of the actual channel. They are not possible
   replacement values for a VM register, heap, or branch. *)
Definition recordedStart p:option ByteString:=
 match snapshots p with x::_::[]=>Some (bytes x)|_=>None end.
Definition recordedPair p:option (ByteString*ByteString):=
 match comparisons p with (x,y)::[]=>Some (bytes x,bytes y)|_=>None end.
Definition signal p:=terminalSample (map stampOf (steps p)).
Lemma linked_reads layout config e p:
 let a:=project layout (attach layout config e p) in
 let m:=measuredImage config in let s:=measuredPlan config in
 negb (interrupted (observed a))=true->
 source m s ByteString (receiptOf a)=recordedStart p /\
 (forall c,advance m (prefix s) (start (receiptOf a))=Some c->
      readBinding m s c=recordedPair p) /\
 terminalSample (map Capture.signature (chronology a))=signal p.
Proof.
 intros a m s.
 change (observed a) with (evidence (attach layout config e p)).
 unfold evidence at 1. cbn [attach monitor]. unfold selectMonitor.
 destruct (pair p layout config) as [[w r]|];[|discriminate].
 destruct (partsAgree layout config e w r p) eqn:H;[|discriminate].
 intros _. pose proof (aligned_sequence _ _ _ _ _ _ H) as L.
 destruct (andb_proj _ _ H) as [T U].
 destruct (exact_cuts _ _ _ _ (proj1 (andb_proj _ _ T))) as
  [x [y [i [j [z [A [_ [_ [_ [_ [_ [D _]]]]]]]]]]]].
 destruct (call_values _ _ _ _ U) as [l [h [c [B [C W]]]]].
 unfold a,recordedStart,recordedPair,signal,m,s. rewrite A,B,L.
 rewrite (proj2 (proj2 (independent layout config e p))).
 split;[exact D|]. split;[intros v E;rewrite C in E;congruence|reflexivity].
Qed.

(* Calculate the first unequal unit of arbitrary-length observations,
   including premature ends. No value or context is enumerated. *)
Fixpoint difference (x y:ByteString):option nat:=
 match x,y with
 | [],[]=>None
 | a::xs,b::ys=>if z_dec a b then option_map S (difference xs ys) else Some O
 | _,_=>Some O end.
Definition conflict (x y:ByteString) n:=
 Capture.nth x n<>Capture.nth y n /\ forall j,j<n->Capture.nth x j=Capture.nth y j.
Lemma byte_scope x:forall y,
 match difference x y with
 | None=>x=y
 | Some n=>conflict x y n end.
Proof.
 induction x as [|a t IH];intros [|b l];cbn [difference].
 - reflexivity.
 - split;[discriminate|intros j N;inversion N].
 - split;[discriminate|intros j N;inversion N].
 - destruct (z_dec a b) as [->|N].
   + specialize (IH l). destruct (difference t l) as [n|].
     * cbn [option_map]. destruct IH as [U V]. split;[exact U|].
       intros [|j] L;[reflexivity|]. apply V;now apply le_S_n.
     * cbn [option_map]. now rewrite IH.
   + split;[cbn [Capture.nth];congruence|intros j L;inversion L].
Qed.
Inductive Reading:=Unobserved|Identical|Diverged (atOffset:nat)|NegativeExit.
Definition compareBytes (x y:option ByteString):Reading:=
 match x,y with
 | Some a,Some b=>match difference a b with None=>Identical|Some n=>Diverged n end
 | _,_=>Unobserved end.
Definition decided r:=match r with Identical|NegativeExit=>true|_=>false end.
Lemma exact_bytes x y:
 match compareBytes x y with
 | Identical=>exists a,x=Some a /\ y=Some a
 | Diverged n=>exists a b,x=Some a /\ y=Some b /\ conflict a b n
 | Unobserved=>x=None \/ y=None
 | NegativeExit=>False end.
Proof.
 destruct x as [a|],y as [b|];cbn [compareBytes];auto.
 pose proof (byte_scope a b) as E. destruct (difference a b) as [n|].
 - exists a,b;auto.
 - subst;exists b;auto.
Qed.
Lemma resolved_bytes x y:decided (compareBytes x y)=true->
 exists a,x=Some a /\ y=Some a.
Proof.
 pose proof (exact_bytes x y) as H. destruct (compareBytes _ _);[|exact (fun _=>H)| |];intuition discriminate.
Qed.
