(* A typed grid is read twice for different purposes: the owner reader
   recovers every cell, the cold display reader resolves damaged scopes.
   Prove the latter is clean from the encoder, without a successful gate. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Selection Restriction Damage ScopeBoundaries ContainerProgram ScopeNative Scopes.
Require ReopenIntent TableDocument TablePayload StyledPayload StyledCodeRun
 SourceLayers SourceBlocks SourceReport RawSource TableWire RowIntervals.
Module G:=TableDocument.
Module P:=TablePayload.
Module L:=SourceLayers.
Module B:=SourceBlocks.
Module R:=ReopenIntent.

Definition isolatedPart p :=
 L.inGrid p=true /\ L.invalidBlock p=false /\ L.invalidInline p=false /\ L.unitRole p false<>ErrorRow.
Fixpoint isolatedParts ps :=
 match ps with []=>True|p::t=>isolatedPart p /\ isolatedParts t end.
Lemma both a b:isolatedParts a->isolatedParts b->isolatedParts (a++b).
Proof. induction a;cbn;tauto. Qed.
Lemma closed refs s :
 L.held (L.inspect refs s)=[] ->L.faults (L.inspect refs s)=[] ->
 L.unresolved (L.inspect refs s) 0=false.
Proof. intros A B0. unfold L.unresolved. now rewrite A,B0. Qed.
Lemma fields refs head col alignment rank f :
 isolatedParts (L.cellParts refs head col alignment rank (B.cellRows (P.encode f))).
Proof.
 rewrite P.finished. destruct f as [|m more text|lang css text|fragment H|es H].
 - repeat split;discriminate.
 - cbn [P.body]. rewrite P.span_rows. cbn [L.cellParts].
   split;[|exact I]. unfold L.ownedField. destruct (InlineProgram.codeCell _) as [[k v]|];[repeat split;discriminate|].
   split;[reflexivity|]. split;[reflexivity|].
   destruct (StyledCodeRun.exact_run m (P.protect more text) text refs) as [A [B0 _]].
   split;[exact (closed _ _ A B0)|discriminate].
 - cbn [P.body]. unfold B.cellRows,InlineProgram.cellOpaque. rewrite P.name_ok. cbn [L.cellParts].
   split;[|exact I]. unfold L.ownedField. rewrite P.name_ok. repeat split;discriminate.
 - cbn [P.body]. destruct H as [_ [_ [_ [T K]]]]. rewrite T. cbn [L.cellParts].
   split;[|exact I]. unfold L.ownedField. rewrite K. split;[reflexivity|]. split;[reflexivity|].
   destruct (StyledPayload.exact_styles refs fragment) as [A [B0 _]]. split;[exact (closed _ _ A B0)|discriminate].
 - cbn [P.body]. destruct H as [_ [_ [_ [T K]]]]. rewrite T. cbn [L.cellParts].
   split;[|exact I]. unfold L.ownedField. rewrite K. split;[reflexivity|]. split;[reflexivity|].
   destruct (StyledPayload.mixed_row refs es) as [A [B0 _]]. split;[exact (closed _ _ A B0)|discriminate].
Qed.
Lemma across refs head xs:forall col align,
 isolatedParts (L.tableParts refs head col align (G.codes xs)).
Proof.
 unfold G.codes. induction xs as [|x t IH];intros col [|a names];try exact I;
 cbn [map L.tableParts];apply both;[apply fields|apply IH|apply fields|apply IH].
Qed.
Inductive GridLine:B.Line->Prop :=
 | cellRow line head align xs:GridLine (B.entry line (B.TableRow head align (G.codes xs)) [])
 | divider line align:GridLine (B.entry line (B.TableRule align) []).
Fixpoint tableLines ls:=match ls with []=>True|l::t=>GridLine l /\ tableLines t end.
Lemma body cs xs:cs<>[] ->G.rectangular (length cs) xs ->
 tableLines (B.blocks (map TableWire.alignment cs) (map G.line (G.rows xs))).
Proof.
 intro N. unfold G.rows. induction xs as [|x t IH];intro H;[exact I|].
 destruct H as [K T]. cbn [map B.blocks].
 assert (A:SourceLex.isEmpty (map TableWire.alignment cs)=false) by (destruct cs;[contradiction|reflexivity]).
 rewrite A,G.as_data by assumption. split;[constructor|now apply IH].
Qed.
Lemma primary g:
 tableLines (B.blocks [] (B.physicalRows beginScope (RawSource.referenceRows beginScope (physical (G.encode g))))).
Proof.
 destruct g as [cs h t N [H T]]. unfold G.encode. cbn [G.specs G.head G.data].
 rewrite G.as_lines.
 pose proof (G.scan_rows (G.lines cs h t) [] (G.all_pipes cs h t)) as Q.
 rewrite !append_nil in Q. cbn [RawSource.referenceRows] in Q. rewrite append_nil in Q.
 rewrite Q,G.physical_rows by apply G.all_pipes.
 unfold G.lines. cbn [map B.blocks SourceLex.isEmpty]. rewrite G.as_header by assumption.
 split;[constructor|]. split;[constructor|now apply body].
Qed.

Lemma preserved ls:tableLines ls ->
 B.protectSpans false 0 ls=ls /\ B.definitions (length ls) ls=ls /\ B.codeGaps ls=ls.
Proof.
 induction ls as [|l ls IH];[repeat split|]. intros [H T].
 destruct (IH T) as [X [Y Z]]. destruct H;cbn [B.protectSpans B.openToSpan B.form B.paragraph
    B.definitions length B.codeGaps B.candidate andb app Nat.ltb Nat.leb];now rewrite X,Y,Z.
Qed.
Theorem shaped g:
 tableLines (B.structure (RawSource.referenceRows beginScope (physical (G.encode g)))).
Proof.
 destruct (preserved _ (primary g)) as [P [D C]].
 unfold B.structure. now rewrite P,D,C;apply primary.
Qed.
Lemma prepared refs ls:tableLines ls ->
 forall base,isolatedParts (L.prepare (length ls) refs base ls).
Proof.
 induction ls as [|l ls IH];intros T start;[exact I|].
 destruct T as [H R0]. destruct H;cbn [L.prepare length B.paragraph B.form L.independent];
 apply both;try (apply IH;assumption);try apply across;repeat split;discriminate.
Qed.
Lemma sweep_clean ps:isolatedParts ps ->forall at_,
 R.faults (L.resolved ps (masks (sweep at_ 0 false [] (map L.partUnit ps))))=[].
Proof.
 induction ps as [|p ps IH];intros C i;[reflexivity|].
 destruct C as [[G0 [B0 [I U]]] T].
 assert (Iso:isolated (L.partUnit p)=true) by (unfold isolated;cbn [L.partUnit grid];now rewrite G0).
 assert (Clean:output (damaged (L.partUnit p)) (L.partUnit p)=false).
 { unfold output,damaged,ScopeProgram.literal,ScopeProgram.report.
   cbn [L.partUnit structuralFault inlineFault]. rewrite B0,I.
   destruct (code (L.partUnit p));reflexivity. }
 cbn [map]. rewrite only_one by exact Iso. unfold solo. rewrite Clean.
 cbn [masks map snd L.resolved R.faults SourceReport.error role].
 destruct (L.unitRole p false);try contradiction;apply IH;assumption.
Qed.
Theorem no_diagnostic g:R.issues (G.encode g)=[].
Proof.
 unfold R.issues,R.entries. rewrite <-joined_damage.
 apply sweep_clean. unfold L.documentParts. apply prepared,shaped.
Qed.
Theorem standalone refs g:
 G.decode refs (map G.wrap (physical (G.encode g)))=Some (G.content g) /\
 R.issues (G.encode g)=[].
Proof. split;[apply G.standalone|apply no_diagnostic]. Qed.
Print Assumptions standalone.
