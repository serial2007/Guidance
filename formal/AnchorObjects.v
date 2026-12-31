(* Nested objects each own their syntax. The link writer concatenates
   their serialized pieces without a final pass over their brackets. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rank StringEditor SourceLex MathKernel MathProgram
 SourceMarkup MathScope MathRepair FormulaLocation FormulaWriterProgram FormulaCodec
 CodePayload CodeSpanProgram CodeSpan CodeStream ObjectStream
 PayloadProgram ImageSpelling ImageNumber ImageLabel ImageLabelProgram
 TargetCodec AttributeCodec LinkWireProgram AnchorWireProgram AnchorFrame.

Lemma quoted_label title meta s : flat (attribute title meta s).
Proof.
 pose proof (encoded_safe title meta s) as A.
 generalize (attribute title meta s) A. intros t. induction t as [|c t IH];intro H;[now split|].
 destruct H as [[_ [_ [B [L [_ [_ [T [M [N _]]]]]]]]] R].
 destruct (IH R) as [P Q]. split.
 - split;[assumption|]. split;[assumption|]. split;auto.
 - cbn [any]. now rewrite T,Q.
Qed.
Lemma plain_target path title meta : plainLabel (linkTarget path title meta).
Proof.
 unfold linkTarget. apply safe_join.
 - destruct path;[repeat split|]. apply (proj1 (quoted_label false false _)).
 - destruct title;[exact I|]. apply safe_join;[repeat split|].
   apply safe_join;[apply (proj1 (quoted_label true meta _))|repeat split].
Qed.

Lemma image_brackets label : plainLabel label -> stable (91::label++[93]).
Proof.
 intros L depth rest. cbn [app length]. rewrite <-app_assoc.
 change (bump 1 (balanced 91 93 (S depth) (label++93::rest))=
  bump (S (length (label++[93]))) (balanced 91 93 depth rest)).
 rewrite (flat_stable _ L),length_app.
 change (bump 1 (bump (length label) (bump 1 (balanced 91 93 depth rest)))=
    bump (S (length label+1)) (balanced 91 93 depth rest)).
 unfold bump. now destruct (balanced _ _ _ _);rewrite ?StringEditor.assoc.
Qed.
Lemma after_image label target refs k tail :
 plainLabel label -> destination target ->
 nestedAnchor (S k) refs (imageWire label target++tail)=nestedAnchor k refs tail.
Proof.
 intros L T. unfold imageWire. cbn [app]. rewrite <-app_assoc. cbn [app].
 rewrite <-app_assoc. cbn [app].
 change (nestedAnchor (S k) refs (33::91::label++93::40::target++41::tail)=
         nestedAnchor k refs tail).
 cbn [nestedAnchor]. cbn [headIs Nat.eqb orb andb skipn].
 rewrite reader_close by assumption. rewrite keep_prefix.
 assert (X:forall s:Text,skipn (S (length s)) (s++93::40::target++41::tail)=40::target++41::tail)
   by (induction s;[reflexivity|exact IHs]).
 cbn [skipn] in X.
 rewrite X,exact_tail by assumption.
 assert (Y:forall s:Text,skipn (S (S (length s))) (40::s++41::tail)=tail)
   by (induction s;[reflexivity|exact IHs]).
 now rewrite Y.
Qed.
Lemma picture label target : plainLabel label -> plainLabel target ->
 destination target -> protectedLabel (imageWire label target).
Proof.
 intros L P D. split;[reflexivity|]. split.
 - replace (imageWire label target) with
    ([33]++(91::label++[93])++[40]++target++[41])
    by (unfold imageWire;cbn [app];rewrite <-app_assoc;reflexivity).
   apply stable_cat;[apply flat_stable;repeat split|].
   apply stable_cat;[now apply image_brackets|].
   apply stable_cat;[apply flat_stable;repeat split|].
   apply stable_cat;[now apply flat_stable|apply flat_stable;repeat split].
 - intros refs tail _ N [|k];[reflexivity|].
   rewrite after_image by assumption. apply N.
Qed.
Lemma inner_image cell pure axes x y path alt title meta :
 protectedLabel (emit (Image cell pure axes x y path alt title meta)).
Proof.
 destruct (decoded_image path title meta alt cell pure axes x y) as [label [sizes [A [_ [B _]]]]].
 cbn [emit]. rewrite A. apply picture;[exact B|apply plain_target|apply (proj1 (admitted _ _ _))].
Qed.

(* The contextual guard may force more units to be quoted. It may not
   turn off protection of units belonging to either enclosing grammar. *)
Definition labelRisk c := orb (orb (Nat.eqb c 91) (Nat.eqb c 93)) (Nat.eqb c 92).
Definition mathRisk c := orb (orb (labelRisk c) (Nat.eqb c 36))
                            (orb (orb (Nat.eqb c 10) (Nat.eqb c 13)) (Nat.eqb c 96)).
Definition mathGuard extra s := orb (any mathRisk s) extra.
Definition codeGuard extra s := orb (any labelRisk s) extra.
Lemma math_units s m :
 any mathRisk s=false -> flat s /\ Body true m s.
Proof.
 induction s as [|c t IH];intro H;[split;[now split|constructor]|].
 apply no_or in H as [U V]. specialize (IH V).
 destruct IH as [[P T] I].
 unfold mathRisk,labelRisk in U.
 repeat match goal with H:orb _ _=false|-_=>apply no_or in H as [? ?] end.
 split.
 - split;[cbn [plainLabel];auto 6|cbn [any];rewrite T;match goal with H:Nat.eqb c 96=false|-_=>now rewrite H end].
 - apply Head.
   + intro E. subst;discriminate.
   + intros _ E. subst;discriminate.
   + unfold stopsInline.
     repeat match goal with H:?x=false|-context[?x]=>rewrite H end. now destruct m.
   + assumption.
Qed.
Lemma guarded_math m extra text :
 flat (spell m false (mathGuard extra text) text).
Proof.
 unfold spell,choice. cbn beta iota zeta.
 assert (P:flat (candidate true m (protectedTex text))).
 { unfold candidate,protectedTex.
   apply flat_cat;[destruct m;split;repeat split|].
   apply flat_cat;[|destruct m;split;repeat split].
   apply flat_cat;[split;repeat split|].
   apply flat_cat;[apply quoted_label|split;repeat split]. }
 destruct (needsProtection text (mathGuard extra text)) eqn:E;[exact P|].
 apply no_or in E as [_ E]. apply no_or in E as [E _].
 destruct (math_units text m E) as [F B].
 assert (A:atEnd true m text=true).
 { unfold atEnd. pose proof (proj2 (supply_end B) []) as H.
   now rewrite ScopeBoundaries.append_nil in H;rewrite H,eq_refl_nat. }
 assert (K:Nat.eqb (peek text) 36=false).
 { destruct text as [|c t];[reflexivity|].
   apply no_or in E as [U _]. apply no_or in U as [U _]. exact (proj2 (no_or _ _ U)). }
 unfold nativeChoice,usable. rewrite K,A. destruct m;cbn [negb andb orb];
   unfold candidate;apply flat_cat;[split;repeat split|apply flat_cat;[exact F|split;repeat split]|split;repeat split|apply flat_cat;[exact F|split;repeat split]].
Qed.
Lemma code_units s : any labelRisk s=false -> noBreak s=false -> plainLabel s.
Proof.
 induction s as [|c t IH];intros L B;[exact I|].
 apply no_or in L as [H T]. apply no_or in B as [N U].
 apply no_or in H as [H C]. apply no_or in H as [A D].
 split;[exact A|]. split;[exact D|]. split;[exact C|]. split;[|now apply IH].
 destruct (Nat.eqb c 10) eqn:E;[apply eqb_true in E;subst;discriminate|reflexivity].
Qed.
Lemma guarded_code extra text : plainLabel (writeCode (codeGuard extra text) text).
Proof.
 set (more:=codeGuard extra text).
 assert (P:plainLabel (CodeSpanProgram.payload more text)).
 { unfold CodeSpanProgram.payload. destruct (protectCode more text) eqn:E.
   - apply safe_join;[repeat split|].
     apply safe_join;[exact (proj1 (quoted_label false false text))|repeat split].
   - unfold protectCode in E. apply no_or in E as [A N]. apply no_or in A as [_ L].
     apply no_or in N as [G _]. now apply code_units. }
 unfold writeCode. fold more. set (s:=CodeSpanProgram.payload more text) in *.
 assert (F:plainLabel (fence s)) by (unfold fence;destruct (any _ _);repeat split).
 apply safe_join;[exact F|]. apply safe_join;[|exact F].
 unfold insideCode. destruct (padding s);[|exact P].
 apply (safe_join [32]);[repeat split|]. apply safe_join;[exact P|repeat split].
Qed.

Definition frame p :=
 match p with
 | Snippet extra s=>Snippet (codeGuard extra s) s
 | Embedded (Math m _ extra s)=>Embedded (Math m false (mathGuard extra s) s)
 | Embedded (Image cell pure axes x y path alt title meta)=>
     Embedded (Image cell pure axes x y path alt title meta)
 end.
Lemma logical_frame p : logical (frame p)=logical p.
Proof. destruct p as [[|]|];reflexivity. Qed.
Definition safeLabel s := noOpen s /\ stable s /\ forall refs,noLink refs s.
Lemma finished s : protectedLabel s -> safeLabel s.
Proof. intros H. split;[exact (proj1 H)|]. split;[exact (proj1 (proj2 H))|now apply no_children]. Qed.
Lemma before l r : protectedLabel l -> safeLabel r -> safeLabel (l++r).
Proof.
 intros [L [A T]] [R [B N]]. split;[now apply open_cat|].
 split;[now apply stable_cat|]. intros refs. now apply T.
Qed.
Lemma skip_code more s tail refs n :
 begins tail=false ->
 nestedAnchor (S n) refs (writeCode more s++tail)=nestedAnchor n refs tail.
Proof.
 intro B. pose proof (@exact_code_width more s tail B) as K.
 set (raw:=writeCode more s) in *.
 assert (E:exists rest, raw=96::rest).
 { unfold raw,writeCode,fence. destruct (any _ _);eexists;reflexivity. }
 destruct E as [rest H]. cbn zeta in K. rewrite H in K |- *.
 change (match codeWidth ((96::rest)++tail) with
   | Some k=>nestedAnchor n refs (skipn k ((96::rest)++tail))
   | None=>nestedAnchor n refs (rest++tail) end=nestedAnchor n refs tail).
 now rewrite K,drop_prefix.
Qed.
Lemma framed_step p tail : safeLabel tail ->
 safeLabel (stitch (encode (frame p)) tail).
Proof.
 intro H. unfold stitch.
 set (piece:=encode (frame p)).
 set (t:=if joins piece tail then separator++tail else tail).
 assert (F:safeLabel t).
 { unfold t. destruct (joins _ _);[apply before;[apply flat_label;split;repeat split|exact H]|exact H]. }
 replace (if joins piece tail then piece++separator++tail else piece++tail) with (piece++t)
   by (unfold t;now destruct (joins _ _)).
 destruct p as [[m separate extra s|cell pure axes x y path alt title meta]|extra s].
 - apply before;[apply flat_label,guarded_math|exact F].
 - apply before;[apply inner_image|exact F].
 - split.
   + apply open_cat;[|exact (proj1 F)]. unfold piece. cbn [frame encode].
     unfold writeCode,fence. now destruct (any _ _).
   + split;[apply stable_cat;[apply flat_stable,guarded_code|exact (proj1 (proj2 F))]|].
     intros refs [|n];[reflexivity|]. unfold piece. cbn [frame encode].
     rewrite skip_code;[apply (proj2 (proj2 F))|].
     unfold t,piece. cbn [frame encode]. rewrite join_edges,code_end.
     destruct (begins tail) eqn:B;[reflexivity|exact B].
Qed.
Definition written parts := writeFrom [] (map frame parts).
Theorem framed parts : safeLabel (written parts).
Proof.
 unfold written. rewrite left_writer. change (safeLabel (rightWire (map frame parts))).
 induction parts;[apply finished,nothing|]. now apply framed_step.
Qed.

Theorem decode_outer refs prior path title label rest : safeLabel label ->
 nextToken refs prior (wrapLink label path title++rest)=
 take (length (wrapLink label path title)) (LinkText label path title).
Proof.
 intros [_ [Stable N]]. unfold wrapLink.
   set (target:=linkTarget path title false).
   destruct (admitted path title false) as [A T]. fold target in A,T.
   assert (Q:nextToken refs prior (((91::[])++label++(93::40::[])++target++[41])++rest)=
     readLink refs false (label++93::40::target++41::rest)).
   { cbn [app]. rewrite <-app_assoc. cbn [app]. rewrite <-app_assoc. reflexivity. }
   rewrite Q. unfold readLink. rewrite Stable.
   change (bump (length label) (balanced 91 93 0 (93::40::target++41::rest))) with (Some (length label+0)).
   rewrite DelimiterLocation.zero,keep_prefix.
   assert (X:forall xs:Text,skipn (S (length xs)) (xs++93::40::target++41::rest)=40::target++41::rest)
     by (induction xs;[reflexivity|exact IHxs]).
   rewrite X,exact_tail,T by assumption. rewrite (N refs _).
   unfold target. rewrite decoded_anchor. cbn [negb andb]. f_equal.
   cbn [app length]. rewrite !length_app. cbn [length]. rewrite length_app. cbn [length].
   now rewrite !DelimiterLocation.succ,!DelimiterLocation.zero.
Qed.

Theorem linked_objects refs prior path title parts rest :
 let label:=written parts in let wire:=wrapLink label path title in
 let first:=nextToken refs prior (wire++rest) in
 width first=length wire /\
 (match op first with
 | LinkText inside url caption=>Some (url,caption,decodeSequence refs inside)
 | _=>None end)=Some (path,title,map logical parts).
Proof.
 intros label wire first.
 assert (F:first=take (length wire) (LinkText label path title)).
 { apply decode_outer,framed. }
 rewrite F. split;[reflexivity|]. cbn [op]. unfold label,written. rewrite complete_stream.
 assert (K:forall xs,map logical (map frame xs)=map logical xs).
 { induction xs;[reflexivity|]. cbn [map]. now rewrite logical_frame,IHxs. }
 now rewrite K.
Qed.
Print Assumptions framed.
Print Assumptions linked_objects.
