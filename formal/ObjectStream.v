(* The decoder receives the concatenation, never the list of payloads
   or their lengths. Arbitrary following text must remain available
   for the next lexical decision. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rank Balance RefHistory SourceLex SourceMarkup
 LocationLoop DelimiterCuts FormulaWriterProgram FormulaCodec
 ImageLabelProgram LinkWireProgram ImageLabel ImageNumber TargetCodec ObjectBinding RecoveryPath.

Inductive Item :=
| Math (display separate protect:bool) (tex:Text)
| Image (cell pure:bool) (axes width height:nat) (path alt title:Text) (metadata:bool).
Definition emit item :=
 match item with
 | Math m separate force tex=>spell m separate force tex
 | Image cell pure axes x y path alt title metadata=>
    match printAlt alt cell pure axes x y with
    | None=>[]
    | Some label=>imageWire label (linkTarget path title metadata)
    end
 end.
Definition wanted item :=
 match item with
 | Math m _ _ tex=>key true tex [] [] m noPlacement
 | Image _ pure axes x y path alt title _=>
    let w:=widthFor (negb pure) axes x in let h:=heightFor axes w y in
    key false path alt title false (placement w h [] [])
 end.

Lemma exact_item item :
 emit item<>[] /\ exists action,
 identityOf (tokenAt (emit item) action)=Some (wanted item) /\
 forall refs prior tail,nextToken refs prior (emit item++tail)=take (length (emit item)) action.
Proof.
 destruct item as [m separate force tex|cell pure axes x y path alt title metadata].
 - split.
   + cbn [emit]. unfold spell. destruct (choice _ _ _ _) as [d p]. now destruct d,m.
   + exists (Equation m tex). split;[reflexivity|intros;apply full_round_trip].
 - destruct (image_round_trip alt cell pure axes x y path title metadata) as [label [sizes [P [G E]]]].
   cbn [emit]. rewrite P. split;[discriminate|].
   exists (Picture path alt (attributesFor sizes title)). split;[|exact E].
   change (wanted (Image cell pure axes x y path alt title metadata)) with (key false path alt title false
     (placement (widthFor (negb pure) axes x) (heightFor axes (widthFor (negb pure) axes x) y) [] [])).
   rewrite <-G. destruct sizes as [[w h]|];destruct title;reflexivity.
Qed.

Definition wire items:=flat_map emit items.
Definition expected item:=(emit item,Some (wanted item)).
Definition observe (t:SourceMarkup.Token):=(slice t,identityOf t).
Lemma consume wire rest : wire<>[] ->
 widthOf (wire++rest) (length wire)=length wire.
Proof.
 intro H. unfold widthOf. rewrite length_app.
 assert (K:S (length wire-1)=length wire) by
  (destruct wire as [|v t];[contradiction|];cbn;now destruct (length t)).
 rewrite K. apply both_way;[apply minR|apply lowerMin;[apply plus_left|apply le_n]].
Qed.
Lemma factor items tail refs : forall fuel prior,
 length (wire items++tail)<=fuel ->
 exists k ctx, map observe (lex fuel refs prior (wire items++tail))=
   map expected items++map observe (lex k refs ctx tail).
Proof.
 induction items as [|i rest IH];intros fuel prior F;[exists fuel,prior;reflexivity|].
 destruct (exact_item i) as [N [action [A E]]].
 change (wire (i::rest)) with (emit i++wire rest) in F |- *.
 rewrite <-app_assoc in F |- *. rewrite length_app in F.
 destruct fuel as [|fuel];[destruct (emit i);[contradiction|inversion F]|].
 assert (B:length (wire rest++tail)<=fuel).
 { destruct (emit i);[contradiction|]. apply le_S_n in F.
   eapply trans;[|exact F]. rewrite StringEditor.comm. apply plus_left. }
 set (input:=emit i++wire rest++tail).
 assert (L:lex (S fuel) refs prior input=
   let a:=nextToken refs prior input in let n:=tokenWidth input a in
   let raw:=firstn n input in
   tokenAt raw (op a)::lex fuel refs (Some (MathProgram.peek (reverseText raw))) (skipn n input)).
 { unfold input. destruct (emit i);[contradiction|reflexivity]. }
 rewrite L. unfold input. rewrite E. unfold tokenWidth. cbn [width op].
 rewrite consume,keep_prefix,drop_prefix by assumption.
 destruct (IH fuel (Some (MathProgram.peek (reverseText (emit i)))) B) as [k [ctx E2]].
 exists k,ctx. cbn [map app]. rewrite E2. unfold observe at 1. now rewrite A.
Qed.

Theorem full_stream refs items :
 map observe (tokens refs (wire items))=map expected items.
Proof.
 pose proof (factor items [] refs (length (wire items)) None) as F.
 rewrite ScopeBoundaries.append_nil in F.
 destruct (F (le_n _)) as [k [ctx E]].
 assert (Z:lex k refs ctx []=[]) by now destruct k. rewrite Z in E. cbn [map] in E.
 now rewrite ScopeBoundaries.append_nil in E.
Qed.
Definition readObjects refs s := map (fun t=>identityOf t) (tokens refs s).
Lemma drop_spelling ts :
 map (@snd Text (option ObjectKey)) (map observe ts)=map (fun t=>identityOf t) ts.
Proof. induction ts;[reflexivity|]. cbn [map]. now rewrite IHts. Qed.
Theorem all_payloads refs items :
 readObjects refs (wire items)=map (fun i=>Some (wanted i)) items.
Proof.
 unfold readObjects. rewrite <-drop_spelling,full_stream.
 induction items;[reflexivity|]. cbn [map]. now rewrite IHitems.
Qed.
Theorem unambiguous (refs:Attributes) items other :
 wire items=wire other ->
 map (fun i=>Some (wanted i)) items=map (fun i=>Some (wanted i)) other.
Proof.
 intro E. rewrite <- (all_payloads refs items),E. apply all_payloads.
Qed.
Print Assumptions factor.
Print Assumptions full_stream.
Print Assumptions all_payloads.
Print Assumptions unambiguous.
