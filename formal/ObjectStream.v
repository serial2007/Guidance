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

Definition readObjects refs s := map (fun t=>identityOf t) (tokens refs s).
