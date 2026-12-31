(* Both components of a destination are arbitrary data. Decode the
   path and the title only after splitting the serialized field. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Restriction SourceLex SourceMarkup
 ImageTarget ImageSpelling ImageLabel ImageNumber ImageLabelProgram
 LocationLoop DelimiterLocation AttributeCodec LinkWireProgram.
Lemma path_plain s : barePath (attribute false false s).
Proof.
 pose proof (encoded_safe false false s) as A.
 generalize (attribute false false s) A. intros u H. induction u as [|c t IH];[exact I|].
 destruct H as [C T]. unfold safeChar in C. repeat match type of C with _ /\ _=>apply proj2 in C end.
 split;[apply C;reflexivity|auto].
Qed.
Lemma title_plain s m : Title (attribute true m s).
Proof.
 pose proof (encoded_safe true m s) as A.
 generalize (attribute true m s) A. intros u H. induction u as [|c t IH];[constructor|].
 destruct H as [[Q [_ [B [L _]]]] T]. apply UnitTitle;auto.
Qed.
Lemma path_nonempty c t : attribute false false (c::t)<>[].
Proof.
 unfold attribute. cbn [flat_map]. destruct (attrUnit false false c) eqn:H;
   [exact (False_ind _ (nonempty_unit _ _ _ H))|discriminate].
Qed.
Lemma trim_title t : trim (tailTitle t)=34::t++[34].
Proof. change (trim (34::t++[34])=34::t++[34]). now apply keep_quoted. Qed.
Lemma past_title x rest t : white x=false ->
 trim ((x::rest)++tailTitle t)=(x::rest)++tailTitle t.
Proof.
 intro W. change (trim (x::rest++(32::34::t)++[34])=x::rest++(32::34::t)++[34]).
 rewrite app_assoc. now apply keep_quoted.
Qed.
Lemma empty_target t : Title t -> destination (60::62::tailTitle t).
Proof.
 intro T. split.
 - exists (state 0 0 false false 34). split;[|repeat split].
   eapply More;[reflexivity|reflexivity|]. eapply More;[reflexivity|reflexivity|].
   apply (with_title [] t I T);repeat split.
 - unfold linkParts. pose proof (past_title 60 [62] t eq_refl) as B. cbn [app] in B. rewrite B.
   change (match trim (tailTitle t) with
     | []=>true
     | c::rest=>andb (orb (ScopeProgram.quoted c) (Nat.eqb c 40))
         (headIs (Nat.eqb (if Nat.eqb c 40 then 41 else c)) (reverseText rest))
     end=true).
   rewrite trim_title,back_join. reflexivity.
Qed.

Theorem admitted path title metadata :
 destination (linkTarget path title metadata) /\
 trim (linkTarget path title metadata)=linkTarget path title metadata.
Proof.
 unfold linkTarget. destruct path as [|x xs].
 - destruct title as [|c t].
   + split;[split;[|reflexivity]|reflexivity].
     exists (state 0 0 false false 62). split;[|repeat split].
     eapply More;[reflexivity|reflexivity|]. eapply More;[reflexivity|reflexivity|constructor].
   + split;[apply empty_target,title_plain|apply (past_title 60 [62]);reflexivity].
 - change (pathWire (x::xs)) with (attribute false false (x::xs)).
   pose proof (path_plain (x::xs)) as P.
   destruct (attribute false false (x::xs)) as [|u us] eqn:E;[now apply path_nonempty in E|].
   destruct title as [|c t].
   + rewrite ScopeBoundaries.append_nil. split;[apply path_only|apply path_trim];exact P.
   + split;[apply path_title;[exact P|apply title_plain]|].
     apply past_title. exact (proj1 (proj1 P)).
Qed.

Lemma bare_split c t : Nat.eqb c 60=false ->
 splitTarget (c::t)=
 let after:=dropWhile (fun x=>negb (white x)) (c::t) in
 (firstn (length (c::t)-length after) (c::t),trim after).
Proof. do 61 (destruct c;[intro;try discriminate;reflexivity|]). reflexivity. Qed.
Lemma split_path c t more : barePath (c::t) ->
 dropWhile (fun x=>negb (white x)) more=more ->
 splitTarget ((c::t)++more)=(c::t,trim more).
Proof.
 intros P M. pose proof (skip_path (c::t) more P) as K. rewrite M in K.
 destruct P as [[_ [A _]] _]. cbn [app] in K |- *. rewrite (bare_split c (t++more) A),K.
 change ((firstn (length ((c::t)++more)-length more) ((c::t)++more),trim more)=(c::t,trim more)).
 rewrite length_app,cancel_end,keep_prefix. reflexivity.
Qed.

Definition titleWire title metadata :=
 match title with []=>[] | _=>34::attribute true metadata title++[34] end.
Lemma split_actual path title metadata :
 splitTarget (linkTarget path title metadata)=(attribute false false path,titleWire title metadata).
Proof.
 unfold linkTarget. destruct path as [|x xs].
 - destruct title;[reflexivity|].
   change ((([]:Text),trim (tailTitle (attribute true metadata (n::title))))=
           ([],34::attribute true metadata (n::title)++[34])). now rewrite trim_title.
 - change (pathWire (x::xs)) with (attribute false false (x::xs)).
   pose proof (path_plain (x::xs)) as P.
   destruct (attribute false false (x::xs)) as [|u us] eqn:E;[now apply path_nonempty in E|].
   destruct title as [|c t].
   + rewrite split_path;[reflexivity|exact P|reflexivity].
   + change (splitTarget ((u::us)++tailTitle (attribute true metadata (c::t)))=
           (u::us,34::attribute true metadata (c::t)++[34])).
     rewrite split_path,trim_title;[reflexivity|exact P|reflexivity].
Qed.
Lemma title_actual title metadata : readTitle (titleWire title metadata)=title.
Proof.
 destruct title as [|c t];[reflexivity|].
 cbn [titleWire readTitle]. rewrite length_app,cancel_end,keep_prefix.
 apply attribute_round_trip.
Qed.
Theorem decoded_anchor path title metadata label :
 anchorToken (linkTarget path title metadata) label=LinkText label path title.
Proof.
 unfold anchorToken. now rewrite split_actual,title_actual,attribute_round_trip.
Qed.
Theorem decoded_image path title metadata text cell pure axes width height :
 let w:=widthFor (negb pure) axes width in let h:=heightFor axes w height in
 exists label sizes,printAlt text cell pure axes width height=Some label /\
 geometry sizes=RecoveryPath.placement w h [] [] /\ plainLabel label /\
 imageToken (linkTarget path title metadata) label=Picture path text
   (match title with []=>sizeAttributes sizes
    | _=>(rawASCII ("title"%md),title)::sizeAttributes sizes end).
Proof.
 intros w h. destruct (emitted_axes cell (negb pure) axes width height) as [sz [V [Y G]]].
 exists (writeAlt text (ImageLabel.metadata cell sz)),sz.
 split;[unfold printAlt;now rewrite Y|]. split;[exact G|].
 split;[apply safe_join;[apply safe_text|now apply safe_meta]|].
 unfold imageToken.
 assert (A:imageParts (writeAlt text (ImageLabel.metadata cell sz))=(text,sz))
   by exact (image_label_round_trip text cell sz V).
 rewrite A,split_actual,attribute_round_trip.
 pose proof (title_actual title metadata) as U.
 destruct title as [|c t];[reflexivity|].
 change (titleWire (c::t) metadata) with (34::attribute true metadata (c::t)++[34]) in U |- *.
 now rewrite U.
Qed.

Definition attributesFor sizes title :=
 match title with []=>sizeAttributes sizes
 | _=>(rawASCII ("title"%md),title)::sizeAttributes sizes end.

Theorem image_round_trip text cell pure axes width height path title metadata :
 let w:=widthFor (negb pure) axes width in let h:=heightFor axes w height in
 exists label sizes,
 printAlt text cell pure axes width height=Some label /\
 geometry sizes=RecoveryPath.placement w h [] [] /\
 forall refs prior rest,
 let wire:=imageWire label (linkTarget path title metadata) in
 nextToken refs prior (wire++rest)=
 take (length wire) (Picture path text (attributesFor sizes title)).
Proof.
 intros w h.
 destruct (decoded_image path title metadata text cell pure axes width height)
  as [label [sizes [E [G [L I]]]]].
 exists label,sizes. split;[exact E|]. split;[exact G|].
 intros refs prior rest wire.
 destruct (admitted path title metadata) as [D T].
 set (dest:=linkTarget path title metadata) in *.
 assert (A:nextToken refs prior (wire++rest)=readLink refs true (label++93::40::dest++41::rest)).
 { unfold wire,imageWire. cbn [app]. rewrite <-app_assoc. cbn [app].
   rewrite <-app_assoc. reflexivity. }
 rewrite A,read_wire,T,I;[reflexivity|exact L|exact D].
Qed.
Print Assumptions decoded_anchor.
Print Assumptions image_round_trip.
