(* All native syntax observations come from one MD4C reply per byte
   string. No callback chooses a source row, range or escape decision. *)
From Corelib Require Import Lists.ListDef Init.Nat.
Require Import EditRender Operations StringEditor Rank Balance Restriction Bridge Damage
 InlineProgram InlineScope CallbackProgram.
Require ScopeBoundaries SourceLex DelimiterCuts ParserBytesProgram ParserBytes ParserPositions.

Definition ordered start xs :=
 forall pos,DelimiterCuts.In pos xs -> start<=pos.
Lemma starts_after s : forall start,ordered (S start) (starts start s).
Proof.
 induction s as [|c s IH];intros start p H;[contradiction|].
 cbn [starts] in H. destruct (Nat.eqb c LF).
 - destruct H as [<-|H];[apply le_n|].
   eapply trans;[|exact (IH _ _ H)]. apply le_S,le_n.
 - eapply trans;[|exact (IH _ _ H)]. apply le_S,le_n.
Qed.
Lemma starts_join l r : forall p,
 starts p (l++r)=starts p l++starts (p+length l) r.
Proof.
 induction l as [|a l IH];intro p;[now rewrite <-plus_n_O|].
 cbn [app starts length]. rewrite IH,<-plus_n_Sm. now destruct (Nat.eqb a LF).
Qed.
Lemma no_lf s : SourceLex.any (Nat.eqb LF) s=false -> forall p,starts p s=[].
Proof.
 induction s as [|x t IH];intros H i;[reflexivity|].
 cbn [SourceLex.any] in H. destruct (Nat.eqb LF x) eqn:E;[discriminate|].
 cbn [starts]. destruct (Nat.eqb x LF) eqn:A;[apply eqb_true in A;subst x;discriminate|].
 now apply IH.
Qed.
Lemma before_stop s : forall p x,DelimiterCuts.In x (starts p s) -> x<=p+length s.
Proof.
 induction s as [|c s IH];intros p x H;[contradiction|].
 cbn [starts] in H. cbn [length]. rewrite <-plus_n_Sm.
 destruct (Nat.eqb c LF);[destruct H as [<-|H]|];[apply le_n_S,plus_left|apply (IH (S p))|apply (IH (S p))];assumption.
Qed.
(* On any monotone pass all starts preceding the cursor are skipped.
   Restarting at the predecessor of a backwards event gives the same
   result as starting from row zero. *)
Lemma fast_forward pos stop earlier :
 (forall x,DelimiterCuts.In x earlier -> x<=pos) ->
 forall first cursor tail, cursor<=pos ->
 rowAt pos first stop (earlier++cursor::tail)=rowAt pos cursor stop tail.
Proof.
 intro H. induction earlier as [|x t IH];intros first cursor tail C.
 - cbn [app rowAt]. now rewrite (proj1 (le_bool _ _) C).
 - cbn [app rowAt]. rewrite (proj1 (le_bool _ _) (H x (or_introl eq_refl))).
   apply IH;[intros y Y;exact (H y (or_intror Y))|exact C].
Qed.
Lemma computed_row pos before line rest :
 SourceLex.any (Nat.eqb LF) line=false ->
 S (length before)<=pos -> pos<S (length before)+length line ->
 let bs:=before++LF::line++rest in
 (rest=[] \/ exists t,rest=LF::t) ->
 rowAt pos 0 (length bs) (starts 0 bs)=(S (length before),S (length before)+length line).
Proof.
 intros N A B bs End. unfold bs. rewrite starts_join.
 change (starts (0+length before) (LF::line++rest)) with
   (S (length before)::starts (S (length before)) (line++rest)).
 rewrite fast_forward;[|intros x X;exact (trans (before_stop before 0 x X) (trans (le_S _ _ (le_n _)) A))|exact A].
 rewrite starts_join,(no_lf line N). cbn [app].
 destruct End as [->|[t ->]].
 - rewrite ScopeBoundaries.append_nil,length_app. cbn [starts rowAt length]. now rewrite <-plus_n_Sm.
 - set (z:=S (length before)+length line).
   change (rowAt pos (S (length before)) (length (before++LF::line++LF::t)) (S z::starts (S z) t)=(S (length before),z)).
   cbn [rowAt]. assert (K:Nat.leb (S z) pos=false).
   { destruct (Nat.leb (S z) pos) eqn:E;[|reflexivity].
     apply le_bool in E. exfalso. exact (@no_cycle pos (trans B (trans (le_S _ _ (le_n _)) E))). }
   rewrite K. destruct z;reflexivity.
Qed.

Theorem source_slice bs depth code p n r :
 receive bs depth code p n=Some r ->
 let a:=rowBegin r in let z:=rowEnd r in
 rowAt p 0 (length bs) (starts 0 bs)=(a,z) /\
 0<n /\ p+n<=length bs /\ a<=p /\ p<z /\
 offset r=p /\ count r=n /\
 slashBefore r=andb (Nat.ltb a p) (preceding bs p) /\
 codeText r=isCode code /\ nested r=Nat.ltb 0 depth.
Proof.
 unfold receive. destruct (rowAt _ _ _ _) as [a z].
 destruct (accepted _ _ _ _ _) eqn:A;[|discriminate].
 intro E. injection E as E. subst r. apply byte_owner in A.
 destruct A as [N [K [L R]]]. repeat split;assumption.
Qed.

(* Match every stored report to a concrete character callback. *)
Inductive FromEvent bs : nat->list Event->Report->Prop :=
 | Here d code p n rest r : receive bs d code p n=Some r ->
    FromEvent bs d (Characters code p n::rest) r
 | Next d e rest r :
   FromEvent bs (match e with Enter k=>if opaque k then S d else d
                              | Leave k=>if opaque k then Nat.pred d else d
                              | _=>d end) rest r ->
   FromEvent bs d (e::rest) r.
Theorem exact_events bs es : forall d r,
 DelimiterCuts.In r (captureEvents bs d es) <-> FromEvent bs d es r.
Proof.
 split.
 - revert d r. induction es as [|e t IH];intros d r H;[contradiction|].
   destruct e;try (apply Next;now apply IH).
   cbn [captureEvents] in H. destruct (receive _ _ _ _ _) as [y|] eqn:G.
   + destruct H as [<-|H];[now apply Here|apply Next;now apply IH].
   + apply Next;now apply IH.
 - intro H. induction H as [d code p n rest r E|d e rest r H IH].
   + cbn [captureEvents]. rewrite E. now left.
   + destruct e;cbn [captureEvents];try exact IH.
     destruct (receive _ _ _ _ _);[now right|exact IH].
Qed.
Theorem no_fabricated_event read bs r :
 DelimiterCuts.In r (collect read bs) ->
 exists d code p n, DelimiterCuts.In (Characters code p n) (delivered (parse read bs)) /\
   receive bs d code p n=Some r.
Proof.
 intro H. apply exact_events in H.
 induction H as [d code p n rest r E|d e rest r H IH].
 - exists d,code,p,n. split;[now left|exact E].
 - destruct IH as [z [code [p [n [A B]]]]]. exists z,code,p,n. split;[now right|exact B].
Qed.
Print Assumptions computed_row.
Print Assumptions no_fabricated_event.
