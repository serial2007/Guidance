(* Physical gaps are built by the splitter. Escapes, formulas, code or
   empty values may change how many cuts occur, never their spelling. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Bridge Selection Restriction Damage Reload ScopeBoundaries InlineProgram InlineScope
 MathProgram MathScope MathKernel SourceLex SourceMarkup FormulaWriterProgram
 FormulaReceiptsProgram FormulaReceipts DelimiterCompetition CellShieldProgram
 CellShield SearchState FormulaFields ReceiptOrder FieldSequence.
Require CallbackProgram ParserBytes.

Fixpoint join (sep:Text) (a:Text) (t:list Text):Text:=
 match t with []=>a|x::xs=>a++sep++join sep x xs end.
Fixpoint offsets (sep:Text) (a:Text) (t:list Text) i:list nat:=
 match t with []=>[]|x::xs=>
    let at_:=length a+i in at_::offsets sep x xs (length sep+at_) end.
Lemma prepend c a xs s i cuts :
 s=join paragraphMarker a xs -> cuts=offsets paragraphMarker a xs (S i) ->
 c::s=join paragraphMarker (c::a) xs /\ cuts=offsets paragraphMarker (c::a) xs i.
Proof. intros -> ->. destruct xs;[now split|]. cbn [join offsets length]. now rewrite <-plus_n_Sm. Qed.
Lemma strip_inv pre : forall s t,stripStart pre s=Some t -> s=pre++t.
Proof.
 induction pre as [|h pre IH];intros s t E;[now injection E|].
 destruct s as [|c s];[discriminate|]. cbn [stripStart] in E.
 destruct (Nat.eqb _ _) eqn:B;[|discriminate]. apply eqb_true in B. now rewrite (IH s t E),B.
Qed.
Lemma split_loop fuel next:forall s i held,length s<=fuel ->
 exists a xs,s=join paragraphMarker a xs /\
 paragraphCuts s i held next=offsets paragraphMarker a xs i.
Proof.
 induction fuel as [|n IH];intros [|c t] i held H;try solve [exists [],[];now split|inversion H].
 change (S (length t)<=S n) in H. apply le_S_n in H.
 assert (step:forall k,exists a xs,c::t=join paragraphMarker a xs /\
           paragraphCuts t (S i) k next=offsets paragraphMarker a xs i).
 { intro k. destruct (IH t (S i) k H) as [a [xs [A B]]].
   exists (c::a),xs. now apply prepend. }
 cbn [paragraphCuts]. destruct held;[|apply step].
 destruct (Nat.eqb _ 92);[apply step|]. destruct (Nat.eqb _ 96);[apply step|].
 unfold startsParagraph. destruct (stripStart _ _) as [u|] eqn:E;[|apply step].
 apply strip_inv in E.
 assert (B:length u<=n).
 { assert (L:length (c::t)=length paragraphMarker+length u) by now rewrite E,length_app.
   cbn [paragraphMarker length] in L. injection L as L.
   rewrite L in H. repeat match type of H with S _<=_=>apply le_S_n in H end.
   eapply trans;[|exact H]. change (length u<=7+length u). rewrite comm. apply plus_left. }
 change (c::t=38::35::120::50::48::50::57::59::u) in E.
 injection E as -> ->.
 destruct (IH u (length paragraphMarker+i) 0 B) as [a [xs [A C]]].
 exists [],(a::xs). split.
 - change (paragraphMarker++u=paragraphMarker++join paragraphMarker a xs). now rewrite A.
 - change (i::paragraphCuts u (length paragraphMarker+i) 0 next=
          i::offsets paragraphMarker a xs (length paragraphMarker+i)). now rewrite C.
Qed.
Theorem paragraph_parts s next:
 exists a xs,s=join paragraphMarker a xs /\
 paragraphCuts s 0 0 next=offsets paragraphMarker a xs 0.
Proof. exact (split_loop (length s) next s 0 0 (le_n _)). Qed.

(* Only the field body is passed to the paragraph scanner. Indices of
   the following fields include all skipped edges, even for empty spans. *)
Inductive Part:=Value (data:Text)|Bar|Space|Tab|Feed|Paragraph.
Definition bytes x:Text:=match x with
 | Value s=>s|Bar=>[124]|Space=>[32]|Tab=>[9]|Feed=>[10]|Paragraph=>paragraphMarker end.
Definition flatten (xs:list Part) :=flat_map bytes xs.
Definition flush (g v:Text) (more:list Field*Text):list Field*Text:=
 match v with []=>more | _=> (field g v::fst more,snd more) end.
Fixpoint assemble g xs:list Field*Text:=
 match xs with
 | []=>([],g)
 | Value []::more=>assemble g more
 | Value v::more=>flush g v (assemble [] more)
 | x::more=>assemble (g++bytes x) more end.
Lemma quiet_app a b :quiet a -> quiet b -> quiet (a++b).
Proof. induction a;cbn [quiet app];tauto. Qed.
Lemma preserved g ps f t:assemble g ps=(f,t) ->
 row f t=g++flatten ps /\ (quiet g->separated f t).
Proof.
 unfold flatten. revert g f t.
 induction ps as [|x ps IH];intros g f t E.
 - injection E as <- <-. cbn [flat_map];rewrite append_nil. now split.
 - destruct x as [[|c v]| | | | |].
   + exact (IH _ _ _ E).
   + cbn [assemble flush] in E.
     destruct (assemble [] ps) as [ys tail] eqn:H.
     specialize (IH [] ys tail H). injection E as <- <-. destruct IH as [A B].
     split.
     * unfold row. cbn [flat_map original gap body bytes]. rewrite <-app_assoc. fold (row ys tail). rewrite A. unfold original. now rewrite <-app_assoc.
     * intro Q. split;[assumption|]. split;[discriminate|apply B;exact I].
   + specialize (IH (g++[124]) _ _ E). rewrite <-app_assoc in IH. split;[exact (proj1 IH)|].
     intro Q. apply (proj2 IH),quiet_app;[exact Q|now split].
   + specialize (IH (g++[32]) _ _ E). rewrite <-app_assoc in IH. split;[exact (proj1 IH)|].
     intro Q. apply (proj2 IH),quiet_app;[exact Q|now split].
   + specialize (IH (g++[9]) _ _ E). rewrite <-app_assoc in IH. split;[exact (proj1 IH)|].
     intro Q. apply (proj2 IH),quiet_app;[exact Q|now split].
   + specialize (IH (g++[10]) _ _ E). rewrite <-app_assoc in IH. split;[exact (proj1 IH)|].
     intro Q. apply (proj2 IH),quiet_app;[exact Q|now split].
   + specialize (IH (g++paragraphMarker) _ _ E). rewrite <-app_assoc in IH. split;[exact (proj1 IH)|].
     intro Q. apply (proj2 IH),quiet_app;[exact Q|repeat split].
Qed.
Definition pieces a xs:=Value a::flat_map (fun x=>Paragraph::[Value x]) xs.
Theorem physical a xs:flatten (pieces a xs)=join paragraphMarker a xs.
Proof.
 revert a. induction xs as [|x xs IH];intro a;[apply append_nil|].
 change (a++paragraphMarker++flatten (pieces x xs)=a++paragraphMarker++join paragraphMarker x xs).
 now rewrite IH.
Qed.
Theorem supplied read ps : ParserBytes.bounded (flatten ps) ->
 let '(fs,t):=assemble [] ps in row fs t=flatten ps /\ Agenda read fs t.
Proof.
 intro B. destruct (assemble [] ps) as [fs t] eqn:E.
 destruct (preserved _ _ _ _ E) as [X Q]. split;[exact X|].
 apply complete_row;[apply Q;exact I|now rewrite X].
Qed.
Theorem actual_parts read s next :ParserBytes.bounded s ->
 exists a xs fs t,
 paragraphCuts s 0 0 next=offsets paragraphMarker a xs 0 /\
 assemble [] (pieces a xs)=(fs,t) /\ row fs t=s /\ Agenda read fs t.
Proof.
 intro B. destruct (paragraph_parts s next) as [a [xs [E K]]].
 rewrite <-physical in E. subst s. pose proof (supplied read _ B) as H.
 destruct (assemble [] _) as [fs t] eqn:C. exists a,xs,fs,t. auto.
Qed.
Print Assumptions paragraph_parts.
Print Assumptions supplied.
Print Assumptions actual_parts.
