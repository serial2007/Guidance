(* The committed source and the renderer's trimmed/expanded copy can
   differ. Admission consults the two draft snapshots and the original
   object. Even equal formulas cannot replace a lost interval. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations StringEditor NativeEdit Damage Rank Balance
 Restriction SourceLex SourceMarkup DraftProgram DraftMove FormulaDraft
 FormulaWriterProgram FormulaCodec FormulaEdges.
Set Implicit Arguments.
Local Set Warnings "-abstract-large-number".
Definition sameMode (x y:bool):=if x then y else negb y.
Lemma mode_exact x y:sameMode x y=true <-> x=y.
Proof. destruct x,y;intuition discriminate. Qed.
Lemma id_exact x y:Nat.eqb x y=true <-> x=y.
Proof. split;[apply eqb_true|intros ->;apply self_equal]. Qed.
Lemma source_exact x y:SourceLex.same x y=true <-> x=y.
Proof.
 split;[apply FormulaCodec.same_exact|intros ->].
 induction y as [|c t IH];[reflexivity|]. cbn [SourceLex.same]. now rewrite self_equal.
Qed.
Definition ready ticket draft latest mode liveMode creating bound n glyph formula
                 old actual display current exclusive writable view :=
 freshDraft ticket (SourceLex.same draft latest) (sameMode mode liveMode) creating bound n glyph
  formula (SourceLex.same old actual) (sameMode display current) exclusive writable view.
Theorem final_gate ticket draft latest mode liveMode creating bound n glyph formula
                 old actual display current exclusive writable view :
 ready ticket draft latest mode liveMode creating bound n glyph formula
        old actual display current exclusive writable view=true <->
 ticket=true /\ draft=latest /\ mode=liveMode /\ bound=true /\
 (creating=true \/ n=1 /\ glyph=true /\ formula=true /\ old=actual /\ display=current) /\
 exclusive=true /\ writable=true /\ view=true.
Proof.
 unfold ready,freshDraft,authorized,sameDraft,sameObject.
 rewrite !andb_iff,or_true,!andb_iff,!source_exact,!mode_exact,id_exact. intuition.
Qed.
Lemma writes accepted blank create displayChanged textChanged :
 submit accepted blank create displayChanged textChanged=true <->
 accepted=true /\ blank=false /\ (create=true \/ displayChanged=true \/ textChanged=true).
Proof.
 unfold submit. rewrite !andb_iff,!or_true. destruct blank;intuition discriminate.
Qed.
Definition publish valid accepted create display was paired draft source empty first last more :=
 let src:=FormulaDraft.candidate draft paired in
 let change:=submit accepted empty create (negb (sameMode display was)) (negb (SourceLex.same src source)) in
 if andb valid change then Some (objectBody create display was first last more,src,display) else None.
Theorem unedited accepted mode source empty first last more :
 publish true accepted false mode mode false source source empty first last more=None.
Proof.
 unfold publish,FormulaDraft.candidate. rewrite (proj2 (source_exact _ _) eq_refl).
 now destruct accepted,mode,empty.
Qed.
Theorem revoked accept create display prior paired draft src empty first last more :
 publish false accept create display prior paired draft src empty first last more=None.
Proof. reflexivity. Qed.
Theorem submitted valid accept create display prior paired draft old empty first last more units s mode :
 publish valid accept create display prior paired draft old empty first last more=Some (units,s,mode) ->
 valid=true /\ accept=true /\ empty=false /\
 s=FormulaDraft.candidate draft paired /\ mode=display /\
 units=objectBody create display prior first last more.
Proof.
 unfold publish. cbn zeta. destruct (andb _ _) eqn:H;[|discriminate].
 apply andb_iff in H as [V Q]. apply writes in Q as [A [E _]].
 intro K. injection K as U T D. now subst.
Qed.
Lemma one_object create display prior first last more :
 countIf (Nat.eqb 65532) (objectBody create display prior first last more)=1.
Proof.
 unfold objectBody. destruct (orb _ _);[|cbn [countIf];now rewrite self_equal].
 destruct (andb display (negb first)),(andb display (orb _ _));cbn [countIf];now rewrite ?self_equal.
Qed.
Theorem live_to_wire events t source selected_ u accept create display prior paired draft old
    empty first last more units s mode refs outside cell label suffix :
 owns t source selected_ -> through events (Some t)=Some u ->
 publish true accept create display prior paired draft old empty first last more=Some (units,s,mode) ->
 exists l r,materialize events source=l++selected_++r /\
 u=range l selected_ /\ grant u units (materialize events source)=l++units++r /\
 countIf (Nat.eqb 65532) units=1 /\
 let wire:=authored mode false cell label s in
 nextToken refs outside (wire++suffix)=
 take (length wire) (Equation display (FormulaDraft.candidate draft paired)).
Proof.
 intros O T P.
 destruct (@submitted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P) as [_ [_ [_ [E [D U]]]]].
 destruct (@successful_write events t source selected_ u units O T) as [l [r [L [R V]]]].
 exists l,r. split;[exact L|]. split;[exact R|]. split;[exact V|]. split.
 - rewrite U. apply one_object.
 - subst mode s. apply authored_pair.
Qed.
Theorem typed_display tex old first last more :
 publish true true true true false true (tex++[36]) old false first last more=
 Some (objectBody true true false first last more,tex,true).
Proof.
 unfold publish,FormulaDraft.candidate. rewrite length_app,cancel_end,keep_prefix. reflexivity.
Qed.
Print Assumptions final_gate.
Print Assumptions live_to_wire.
Print Assumptions typed_display.
