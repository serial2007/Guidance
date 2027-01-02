(* Execute arbitrary finite receipts. Only the initial process data and
   external effects cross this boundary. In particular no PC, SSA register,
   branch direction, comparison bit or final machine state is an input. *)
Require Export Frontier.
Local Open Scope uint63_scope.

Record Reply:=reply {exceptional:bool; payload:Value; memory:Heap}.
Record Event (D:Type):=event { answer:option Reply; captures:list (Z*D) }.
Arguments answer {D}.
Arguments captures {D}.
Fixpoint atPointer {D:Type} addr (xs:list (Z*D)) :=
 match xs with []=>None | (p,d)::t=>if Z.eqb p addr then Some d else atPointer addr t end.

Definition heap_dec (a b:Heap):{a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Definition shape_dec a b:
 {stackShape (regions a)=stackShape (regions b)}+
 {stackShape (regions a)<>stackShape (regions b)}.
Proof. repeat decide equality. Defined.
Definition value_dec (a b:Value):{a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Definition effects_dec s d h : {effects s d h}+{~effects s d h}.
Proof.
 unfold effects. destruct (shape_dec h (ram s)) as [A|A];[|right;intuition].
 destruct (flag (hi d) 4);[|left;intuition discriminate].
 destruct (heap_dec h (ram s));[left|right];intuition.
Defined.
Definition fits_dec op v:{resultFits op v}+{~resultFits op v}.
Proof.
 unfold resultFits. destruct (I.eqb (width op) 0);[apply value_dec|].
 destruct (fits (width op) (raw v)),(fits (width op) (missing v));
   [left|right|right|right];intuition discriminate.
Defined.
Fixpoint args_dec s h v xs:{postArgs s h v xs}+{~postArgs s h v xs}.
Proof.
 destruct xs as [|d [|a xs]];cbn [postArgs];[left;trivial|right;now intro|].
 destruct (operand (symbols s) (regs (active s)) a) as [x|];[|right;now intro].
 destruct (args_dec s h v xs) as [T|T];[|right;intuition].
 destruct (flag (kind d) 8) eqn:F.
 - destruct (value_dec v x);[|right;intuition].
   destruct (flag (kind d) 4),(compatible h d x);
      [left|right|left|left];intuition discriminate.
 - destruct (flag (kind d) 4),(compatible h d x);
      [left|right|left|left];intuition discriminate.
Defined.

Definition respond s op d xs a:Result :=
 if StorageABI.permitted s op d xs (exceptional a) (payload a) (memory a) then
 if argumentsValid s xs then
 if effects_dec s d (memory a) then
 if exceptional a then
   if flag (hi d) 1 then Unresolved else
   if defined (payload a) then
   if fits 128 (raw (payload a)) then thrownResult s op (payload a) (memory a)
   else Unresolved else Unresolved
 else
   if flag (hi d) 2 then Unresolved else
   if fits_dec op (payload a) then
   if compatible (memory a) d (payload a) then
   if args_dec s (memory a) (payload a) xs then
     normalResult s op (payload a) (memory a)
   else Unresolved else Unresolved else Unresolved
 else Unresolved else Unresolved else Unresolved.
Lemma admitted s op d xs a:
 respond s op d xs a<>Unresolved->argumentsValid s xs=true /\
 abiEffect s op d xs (respond s op d xs a).
Proof.
 unfold respond.
 destruct (StorageABI.permitted _ _ _ _ _ _ _) eqn:Permit;[|contradiction].
 destruct (argumentsValid s xs), (effects_dec s d (memory a));try now intros H;exfalso;apply H.
 split;[reflexivity|]. destruct (exceptional a).
 - destruct (flag (hi d) 1) eqn:N;[contradiction|].
   destruct (defined (payload a)) eqn:V;[|contradiction].
   destruct (fits 128 (raw (payload a))) eqn:B;[|contradiction].
   now apply abiThrows.
 - destruct (flag (hi d) 2) eqn:N;[contradiction|].
   destruct (fits_dec op (payload a));[|contradiction].
   destruct (compatible (memory a) d (payload a)) eqn:C;[|contradiction].
   destruct (args_dec s (memory a) (payload a) xs);[|contradiction].
   now apply abiReturns.
Qed.
Definition perform p s i ans :=
 match opcode i with
 | Op_qt | Op_library=>match args i,ans with
   | d::xs,Some a=>respond s i d xs a
   | _,_=>Unresolved end
 | _=>dispatch p s i end.
Lemma implemented p s i a:
 perform p s i a<>Unresolved->outcomes p s i (perform p s i a).
Proof.
 unfold perform,outcomes. destruct (opcode i) eqn:Op;try (intros;reflexivity).
 2:{ intros _. symmetry. now apply compare_semantics. }
 2:{ intros _. now apply (proj1 (local_exact p s i _ Op)). }
 2:{ intros _. now apply (proj1 (number_exact p s i _ Op)). }
 2:{ intros _. now apply (proj1 (integer_exact p s i _ Op)). }
 3:{ intros _. now apply (proj1 (record_exact p s i _ Op)). }
 3:{ intros _. now apply (proj1 (catch_exact p s i _ Op)). }
 3:{ intros _. now apply (proj1 (narrow_exact p s i _ Op)). }
 all:destruct (args i),a;try contradiction.
 all:intro H;apply admitted in H;destruct H as [V T];rewrite V;exact T.
Qed.

Record Cursor (D:Type):=cursor {
 now:State; rest:list (Event D); past:history
}.
Arguments cursor {D}.
Arguments now {D}.
Arguments rest {D}.
Arguments past {D}.

Definition enact {D} p s (ev:Event D) :=
 match fetch p (pc s) with
 | None=>Unresolved
 | Some i=>perform p s i (answer ev) end.
Lemma enact_sound {D} p s (ev:Event D):
 enact p s ev<>Unresolved->transition p s (enact p s ev).
Proof.
 unfold enact,transition. destruct (fetch p (pc s));[apply implemented|contradiction].
Qed.
(* Stop at the next anchor in the outer invocation. Each consumed event
   represents one actual step, never an arbitrarily chosen iteration bound. *)
Fixpoint until {D} p dest s (events:list (Event D)) log :option (Cursor D):=
 if match stack s with []=>I.eqb (pc s) dest | _=>false end
 then Some (cursor s events log)
 else match events with
 | []=>None
 | a::tail=>match enact p s a with
   | Next t=>until p dest t tail (s::log)
   | _=>None end end.
Definition segment {D} p dest (r:Cursor D):=
 until p dest (now r) (rest r) (past r).
Lemma segment_sound {D} p dest (r u:Cursor D):
 segment p dest r=Some u ->forall b,evaluates p (now u) b->evaluates p (now r) b.
Proof.
 destruct r as [s es h]. unfold segment;cbn [now rest past].
 revert s h. induction es as [|a es IH];intros s h;
  cbn [until];destruct (match stack s with []=>I.eqb (pc s) dest|_=>false end);
  try (intro E;inversion E;subst;auto;fail);try discriminate.
 destruct (enact p s a) as [t|b|] eqn:N;try discriminate.
 intros E b Y. eapply advanced;[|exact (IH t (s::h) E b Y)].
 rewrite <-N. apply enact_sound. rewrite N;discriminate.
Qed.

Fixpoint advance {D} p stops (r:Cursor D):option (Cursor D):=
 match stops with
 | []=>Some r
 | dest::tail=>match segment p dest r with
   | Some u=>advance p tail u | None=>None end end.
Definition finish {D} p (r:Cursor D):option bool:=
 match rest r with
 | ev::[]=>match enact p (now r) ev with Finish b=>Some b|_=>None end
 | _=>None end.
Theorem replay_sound {D} p stops (r u:Cursor D) b:
 advance p stops r=Some u->finish p u=Some b->evaluates p (now r) b.
Proof.
 revert r. induction stops as [|d ds IH];intros r A F.
 - cbn [advance] in A. inversion A;subst. unfold finish in F.
   destruct (rest u) as [|e [|x xs]];try discriminate.
   destruct (enact p (now u) e) as [|k|] eqn:J;try discriminate.
   inversion F;subst. apply returned. rewrite <-J.
   apply enact_sound. rewrite J;discriminate.
 - cbn [advance] in A. destruct (segment p d r) as [v|] eqn:E;[|discriminate].
   exact (segment_sound p d r v E b (IH _ A F)).
Qed.

Record Schedule:=schedule {
 prefix:list Id; suffix:list Id; cone:Expression;
 inputPC:Id; inputReg:Id; encodedPC:Id; decodedPC:Id; decodedReg:Id
}.
(* There is one compiled itinerary. Its measured prefix specifies
   each visit and ends at the actual comparator call. No second walk
   may skip a required call or select an earlier occurrence. *)
Fixpoint comparisonPC xs:Id:=
 match xs with []=>0 | loc::[]=>loc | _::t=>comparisonPC t end.
Fixpoint throughSite loc xs :=
 match xs with []=>[] | h::t=>h::(if I.eqb loc h then [] else throughSite loc t) end.
Definition issued plan:=throughSite (encodedPC plan) (prefix plan).
Definition sampled plan:=throughSite (inputPC plan) (prefix plan).
Definition onSite plan (s:State):=
 I.eqb (pc s) (comparisonPC (prefix plan)).
Definition comparator p plan := fetch p (comparisonPC (prefix plan)).
(* Bind observations to actual pointer operands of the comparison call.
   Caller memory may alias; the same address selects the same sample. *)
Definition readBinding {D} p plan (r:Cursor D):option (D*D):=
 let s:=now r in
 if onSite plan s then match comparator p plan,rest r with
 | Some i,ev::_=>
    match args i with
    | _::l::r::[]=>
      let get:=scalar (symbols s) (regs (active s)) in
      match get l,get r with
      | Some a,Some b=>match atPointer a (captures ev),atPointer b (captures ev) with
        | Some u,Some v=>Some (u,v)|_,_=>None end
      | _,_=>None end
    | _=>None end
 | _,_=>None end else None.

(* A generic implication cut with an explicit definedness obligation.
   If the guard fails, no child can be blamed for the parent's failure. *)
Definition guard (k:nat) (a:bool) {P:Prop} (r:ProofOf P) :ProofOf P.
Proof.
 refine (combine (pending k (a=true) (decideBool _ _)) (under a r) (fun H K=>K H) _).
 intro N. destruct a;[right;intro R;exact (N (R eq_refl))|left;discriminate].
Defined.
Definition present {A} (v:option A):bool:=match v with None=>false|Some _=>true end.
Definition otherwise {A} (fallback:A) (v:option A):A :=
 match v with Some x=>x|None=>fallback end.
(* The fallback is private to guarded term construction and has no effect
   on the truth or the witness of an absent segment. *)
Definition nextCursor {D} p d (r:Cursor D):=otherwise r (segment p d r).
Fixpoint chain {D} (p:Program) (stops:list Id) (r:Cursor D)
  {P:Prop} (next:Cursor D->ProofOf P) (k:nat) :ProofOf P:=
 match stops with
 | []=>next r
 | d::tail=>let u:=segment p d r in
   guard k (present u) (chain p tail (nextCursor p d r) next (S k))
 end.
Local Close Scope uint63_scope.

(* An open execution record is evidence, not a type of successful runs.
   None denotes the absence of the reopened object (including interruption).
   Neither an execution path nor the displayed answer is a constructor field. *)
Record Run (D:Type):=run {
 entryData:Input; logData:list (Event D)
}.
Arguments entryData {D}.
Arguments logData {D}.

Definition start {D} (a:Run D):Cursor D:=cursor (initial (entryData a)) (logData a) [].
(* Read semantic data only from a measured address at the specified
   program point. A missing observation is not a default document. *)
Definition observeAt {D} reg (c:option (Cursor D)):option D :=
 match c with
 | Some r=>match rest r,lookup (regs (active (now r))) reg with
   | ev::_,Some v=>if defined v then atPointer (wrap 64%uint63 (raw v)) (captures ev) else None
   | _,_=>None end
 | None=>None end.
Definition sameBit (a b:option bool):bool:=
 match a,b with Some x,Some y=>if x then y else negb y|_,_=>false end.
Definition option_dec {D:Type} (dec:forall x y:D,{x=y}+{x<>y})
 (a b:option D):{a=b}+{a<>b}.
Proof. decide equality. Defined.

Section Compilation.
Variable p:Program.
Variable plan:Schedule.
Variable D:Type.
Variable dec:forall x y:D,{x=y}+{x<>y}.
Definition source (a:Run D):=observeAt (inputReg plan)
  (advance p (sampled plan) (start a)).
Definition decode (wire:option (Cursor D)):option D :=
 match wire with
 | Some boundary=>observeAt (decodedReg plan) (segment p (decodedPC plan) boundary)
 | None=>None end.
Definition matchInput (original:D) (a:Run D) :=
 match source a with Some d=>if dec original d then true else false | None=>false end.
Definition encode (original:D) (a:Run D):=
 if matchInput original a then advance p (issued plan) (start a) else None.
Definition output (d:D) (a:Run D):=decode (encode d a).
Definition proofPlan (original:D) (a:Run D) :=
 let e:=cone plan in
 let k:=arity e+3 in
 let j:=k+Datatypes.length (prefix plan) in
 let t:=S j+Datatypes.length (suffix plan) in
 @chain D p (prefix plan) (start a) (Some original=output original a) (fun atCall=>
   let pair:=readBinding p plan atCall in
   let data:=otherwise (original,original) pair in
   guard j (present pair)
    (@chain D p (suffix plan) atCall (Some original=output original a) (fun last=>
      let b:=finish p last in
      let h:=directHistory p (pc (now atCall)) (past last) in
      guard t (present b)
       (guard (S t) (sameBit b (runExpr p e h))
        (guard (S (S t)) (matchInput original a)
         (guard (S (S (S t))) (present (output original a))
         (reduceEquality p e (option_dec dec) (Some original)
           (receipt (option D) (Some (fst data)) (Some (snd data)) (output original a) h))))))
     (S j))) k.

Definition frozenKeys ids:=forall d a,keys (proofPlan d a)=ids.
Definition VC k d a:=forall P,member (k,P) (frontier (proofPlan d a))->P.

Theorem all_sufficient ids (frozen:frozenKeys ids) d a:
 (forall k,member k ids->VC k d a)->output d a=Some d.
Proof.
 intro H. symmetry. apply (discharge (proofPlan d a)).
 intros k P M. refine (H k _ P M). rewrite <-(frozen d a).
 now apply (named _ _ P).
Qed.
(* The guard rule entails its independent premise as well as its
   continuation. These eliminations connect G to the original machine. *)

Lemma guard_inv {P} k flag (r:ProofOf P):
 satisfies (frontier (guard k flag r))->flag=true /\ satisfies (frontier r).
Proof.
 intro H. assert (A:flag=true) by (apply (H k);now left).
 split;[exact A|]. intros i Q M.
 apply (H i (restricted flag Q));[right|exact A].
 change (member (i,restricted flag Q)
    (map (fun f:Formula=>(fst f,restricted flag (snd f))) (frontier r))).
 revert M. generalize (frontier r);intro xs.
 induction xs as [|u xs IH];cbn;[tauto|].
 intros [E|T];[subst;now left|right;now apply IH].
Qed.
Lemma chain_inv {P} stops r (cont:Cursor D->ProofOf P) k:
 satisfies (frontier (chain p stops r cont k))->
 exists u,advance p stops r=Some u /\ satisfies (frontier (cont u)).
Proof.
 revert r k. induction stops as [|d ds IH];intros r k H.
 - now exists r.
 - cbn [chain] in H. apply guard_inv in H. destruct H as [A B].
   unfold nextCursor in B. cbn [advance]. destruct (segment p d r) as [v|];[exact (IH v (S k) B)|discriminate].
Qed.
Lemma parts {A B C} (l:ProofOf A) (r:ProofOf B) forward backward:
 satisfies (frontier (@combine A B C l r forward backward))->
 satisfies (frontier l) /\ satisfies (frontier r).
Proof.
 intro H. split;intros k P M;apply (H k);apply union;auto.
Qed.
Lemma accepted {T:Type} (eqd:forall a b:T,{a=b}+{a<>b}) e (d:T) a:
 satisfies (frontier (reduceEquality p e eqd d a))->runExpr p e (trace a)=Some true.
Proof.
 unfold reduceEquality,relay,reflectCheck. intro H.
 apply parts in H. destruct H as [_ H].
 apply parts in H. destruct H as [H _].
 apply parts in H. exact (discharge _ (proj1 H)).
Qed.
Lemma joined a b:sameBit a b=true -> b=Some true -> a=Some true.
Proof. intro H;intro E;subst. destruct a as [[|]|];congruence || discriminate. Qed.
Lemma connect {T} ds (r:Cursor T) u:
 advance p ds r=Some u->forall b,evaluates p (now u) b->evaluates p (now r) b.
Proof.
 revert r. induction ds as [|d ds IH];intros r A b W.
 - cbn [advance] in A. inversion A;subst;assumption.
 - cbn [advance] in A. destruct (segment p d r) as [v|] eqn:E;try discriminate.
   exact (segment_sound p d r v E b (IH _ A _ W)).
Qed.
Theorem realized ids (fixed:frozenKeys ids) d a:
 (forall k,member k ids->VC k d a)->evaluates p (initial (entryData a)) true.
Proof.
 intro H. assert (Q:satisfies (frontier (proofPlan d a))).
 { intros k P M. refine (H k _ P M). rewrite <-(fixed d a). now apply (named _ _ P). }
 unfold proofPlan in Q.
 destruct (chain_inv _ _ _ _ Q) as [atCall [L C]].
 destruct (guard_inv _ _ _ C) as [_ K].
 destruct (chain_inv _ _ _ _ K) as [last [R F]].
 destruct (guard_inv _ _ _ F) as [_ Y].
 destruct (guard_inv _ _ _ Y) as [Match O].
 destruct (guard_inv _ _ _ O) as [_ U].
 destruct (guard_inv _ _ _ U) as [_ Valid].
 apply (connect _ _ _ L). eapply replay_sound;[exact R|].
 exact (joined _ _ Match (accepted _ _ _ _ Valid)).
Qed.
End Compilation.

(* Replay cannot restrict the allowed outcomes to a convenient subset.
   Build the external event directly from a derivation of the ABI relation. *)
Lemma reply_complete s i d args v:
 argumentsValid s args=true -> abiEffect s i d args v ->
 exists a,respond s i d args a=v.
Proof.
 intros Pre R.
 destruct R as [u h Permit N E F C T|u h Permit N E F C].
 - exists (reply false u h). unfold respond. cbn [exceptional payload memory].
   rewrite Permit,Pre,N,C. destruct (effects_dec s d h),(fits_dec i u),(args_dec s h u args);
     try contradiction;reflexivity.
 - exists (reply true u h). unfold respond. cbn [exceptional payload memory].
   rewrite Permit,Pre,N,F,C. destruct (effects_dec s d h);[reflexivity|contradiction].
Qed.
Lemma effect_complete p s i v:outcomes p s i v->v<>Unresolved->
 exists a,perform p s i a=v.
Proof.
 unfold outcomes,perform. destruct (opcode i) eqn:Op;try (intros;now exists None).
 2:{ intro E. intros _. exists None. now rewrite (compare_semantics s i Op). }
 2:{ intro E. intros _. exists None. exact (proj2 (local_exact p s i _ Op) E). }
 2:{ intro E. intros _. exists None. exact (proj2 (number_exact p s i _ Op) E). }
 2:{ intro E. intros _. exists None. exact (proj2 (integer_exact p s i _ Op) E). }
 3:{ intro E. intros _. exists None. exact (proj2 (record_exact p s i _ Op) E). }
 3:{ intro E. intros _. exists None. exact (proj2 (catch_exact p s i _ Op) E). }
 3:{ intro E. intros _. exists None. exact (proj2 (narrow_exact p s i _ Op) E). }
 all:destruct (args i) as [|d xs];[intros;contradiction|].
 all:destruct (argumentsValid s xs) eqn:U;[|intros;contradiction].
 all:intros E _;destruct (reply_complete _ _ _ _ _ U E) as [a H];now exists (Some a).
Qed.
Lemma step_complete p s v:transition p s v->v<>Unresolved->
 forall (D:Type) (facts:list (Z*D)),exists a,enact p s (event D a facts)=v.
Proof.
 unfold transition,enact. destruct (fetch p (pc s)).
 - intros H N D facts. exact (effect_complete _ _ _ _ H N).
 - intros;congruence.
Qed.
Inductive plays {D:Type} (p:Program):State->list (Event D)->bool->Prop:=
 | playDone s b e:enact p s e=Finish b->plays p s (e::[]) b
 | playNext s t e es b:enact p s e=Next t->plays p t es b->plays p s (e::es) b.
Theorem faithful (D:Type) p s b:
 evaluates p s b <-> exists es:list (Event D),plays p s es b.
Proof.
 split.
 - intro E. induction E as [s b V|s t b V _ IH].
   + destruct (step_complete p s _ V (fun H=>match H with end) D []) as [a K].
     exists (event D a []::[]). now apply playDone.
   + destruct IH as [es J].
     destruct (step_complete p s _ V (fun H=>match H with end) D []) as [a K].
     exists (event D a []::es). eapply playNext;eassumption.
 - intros [es H]. induction H.
   + apply returned. rewrite <-H. apply enact_sound. rewrite H;discriminate.
   + eapply advanced;[|exact IHplays]. rewrite <-H. apply enact_sound. rewrite H;discriminate.
Qed.
Print Assumptions faithful.
