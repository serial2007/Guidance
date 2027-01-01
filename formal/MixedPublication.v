(* Surrogate and CR/LF seam guards for arbitrary mixtures of native
   formulas, images and code. The cut includes both internal separators,
   but neither of the two independently serialized neighbouring objects. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor Native NativeEdit Rank Balance
 Bridge Selection Damage Restriction ScopeBoundaries MathProgram MathScope FormulaWriterProgram
 ImageLabelProgram SourceLex SourceMarkup ObjectStream CodeSpanProgram CodeStream CodeSeam
 CommandProgram.
Require RuleSeam Middle SourceSurvival PageUpdate Commands SeamReparse CodeIndex.

Definition edges s:=
 (exists c t,s=c::t /\ RuleSeam.plain c /\ c<>LF) /\
 (exists l c,s=l++[c] /\ RuleSeam.plain c).
Lemma keyed p:edges (encode p).
Proof.
 destruct p as [[m outside forced tex|cell pure mask w h path alt title metadata]|wide text].
 - cbn [encode emit]. unfold spell,candidate. destruct (choice _ _ _ _) as [d s].
   split.
   + destruct d,m;cbn [beginToken app];eexists _,_.
     all:split;[reflexivity|split;[split;[apply le_bool;reflexivity|discriminate]|discriminate]].
   + rewrite app_assoc. generalize (beginToken d m++s). intro prefix.
     destruct d,m;cbn [endToken].
     all:try (exists prefix,36;split;[reflexivity|split;[apply le_bool;reflexivity|discriminate]]).
     all:rewrite <-app_assoc || idtac.
     all:match goal with |-exists l c,?a++(?b::?x::[])=_ /\ _ =>
         exists (a++[b]),x;split;[now rewrite <-app_assoc|split;[apply le_bool;reflexivity|discriminate]] end.
 - pose proof (proj1 (exact_item (Image cell pure mask w h path alt title metadata))) as N.
   cbn [encode emit] in N|-*. destruct (printAlt _ _ _ _ _ _) as [label|];[|contradiction].
   unfold imageWire. split.
   + exists 33,([91]++label++(93::40::[])++LinkWireProgram.linkTarget path title metadata++[41]).
     split;[reflexivity|]. split;[split;[apply le_bool;reflexivity|discriminate]|discriminate].
   + rewrite !app_assoc. eexists _,41. split;[reflexivity|]. split;[apply le_bool;reflexivity|discriminate].
 - cbn [encode]. unfold writeCode,fence. destruct (any _ _).
   + split;[eexists 96,_;split;[reflexivity|split;[split;[apply le_bool;reflexivity|discriminate]|discriminate]]|].
     rewrite app_assoc. generalize ((96::[96])++insideCode (payload wide text)). intro prefix.
     exists (prefix++[96]),96. split;[now rewrite <-app_assoc|split;[apply le_bool;reflexivity|discriminate]].
   + split;[eexists 96,_;split;[reflexivity|split;[split;[apply le_bool;reflexivity|discriminate]|discriminate]]|].
     rewrite app_assoc. eexists _,96. split;[reflexivity|split;[apply le_bool;reflexivity|discriminate]].
Qed.

Lemma together a b:edges a -> edges b ->edges (stitch a b).
Proof.
 intros [[c [t [-> [L H]]]] _] [_ [p [x [-> X]]]].
 unfold stitch. destruct (joins _ _);split.
 - eexists c,_. split;[reflexivity|auto].
 - rewrite !app_assoc. eexists _,x. split;[reflexivity|exact X].
 - eexists c,_. split;[reflexivity|auto].
 - rewrite !app_assoc. eexists _,x. split;[reflexivity|exact X].
Qed.
Lemma framed parts:serialized parts=[] \/ edges (serialized parts).
Proof.
 rewrite CodeIndex.as_right. induction parts as [|p t IH];[now left|].
 right. cbn [rightWire]. destruct IH as [E|E].
 - rewrite E,stitch_nil. apply keyed.
 - apply together;[apply keyed|exact E].
Qed.
Lemma both_seams l old r:
 let src:=serialized l++old++serialized r in
 seam src (length (serialized l))=true /\
 seam src (length (serialized l)+length old)=true.
Proof.
 intro src. unfold src. split.
 - destruct (framed l) as [E|[_ [a [c [E P]]]]].
   + rewrite E. apply Middle.start_ok.
   + rewrite E,length_app,<-app_assoc. apply RuleSeam.last_safe,P.
 - rewrite app_assoc,<-length_app.
   destruct (framed r) as [E|[[c [t [E [P N]]]] _]].
   + rewrite E,append_nil. apply Middle.end_ok.
   + rewrite E. apply RuleSeam.first_safe;[exact P|auto].
Qed.
Theorem write_mixed read cap base pages l old r new :
 let left:=serialized l in let right:=serialized r in
 let raw:=serialized (l++old++r) in
 let cut:=replacement left (serialized old) right in
 let add:=replacement left (serialized new) right in
 let dest:=serialized (l++new++r) in
 SourceSurvival.Written base raw pages ->length raw<=cap ->length dest<=cap ->
 publishSlice cap raw (Offset (length left)) (Offset (length left+length cut)) add=Some dest /\
 SourceSurvival.RetainedAfter base dest
    (PageUpdate.project (length left) (length cut) (length add) pages) /\
 decodeSequence (SeamReparse.names read dest) dest=map logical (l++new++r) /\
 splice dest (length left) (length add) cut=raw /\
 decodeSequence (SeamReparse.names read raw) raw=map logical (l++old++r).
Proof.
 intros left right raw cut add dest W L U.
 assert (A:raw=left++cut++right) by apply three.
 assert (B:dest=left++add++right) by apply three.
 assert (G:publishSlice cap raw (Offset (length left)) (Offset (length left+length cut)) add=Some dest).
 { rewrite A in L|-*. rewrite B in U|-*. destruct (both_seams l cut r) as [X Y].
   exact (@Commands.full_intent cap left cut right add L U X Y). }
 split;[exact G|]. split.
 - pose proof (SourceSurvival.next_version base raw pages (length left) (length left+length cut)
                    cap add dest W G) as P. rewrite sub_plus in P. exact (proj1 P).
 - split;[apply complete_stream|]. split;[rewrite A,B;apply write_exact|apply complete_stream].
Qed.
Print Assumptions write_mixed.
