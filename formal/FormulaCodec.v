(* Total formula embedding. Parse the writer's string, including its
   opener and closer, before decoding any protected data. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor Rank Balance
 SourceLex InlineProgram SourceMarkup MathKernel MathProgram MathScope MathRepair
 LinkWireProgram PayloadProgram FormulaWriterProgram FormulaLocation
 LocationLoop DelimiterLocation DelimiterCuts ImageTarget AttributeCodec.

Lemma same_exact a b : same a b=true -> a=b.
Proof.
 revert b. induction a as [|x t IH];intros [|y u] H;try reflexivity;try discriminate.
 cbn [same] in H. destruct (Nat.eqb x y) eqn:E;[|discriminate].
 apply eqb_true in E. now rewrite E,(IH u H).
Qed.
Lemma plain_read s force : needsProtection s force=false ->
 blank s=false /\ trim s=s /\ decodePayload s=s.
Proof.
 unfold needsProtection. intro H. apply no_or in H as [H _].
 apply no_or in H as [H A]. apply no_or in H as [N S].
 destruct (same (trim s) s) eqn:E;[|discriminate].
 apply same_exact in E. split.
 - destruct (blank s) eqn:B;[|reflexivity]. unfold blank in B.
   unfold trim in E. destruct (leftTrim s);[|discriminate].
   change ([]=s) in E. subst. discriminate.
 - split;[exact E|]. unfold starts in A. unfold decodePayload.
   destruct (stripStart _ _) in A |- *;[discriminate|reflexivity].
Qed.

Lemma trim_wrapper s c : white c=true -> blank s=false ->
 blank (c::s++[c])=false /\ trim (c::s++[c])=trim s.
Proof.
 intros W B. unfold blank,leftTrim in B.
 assert (L:dropWhile white (s++[c])=dropWhile white s++[c]).
 { clear W. induction s as [|x t IH];[discriminate|].
   cbn [app dropWhile] in B |- *. destruct (white x);auto. }
 unfold blank,trim,leftTrim.
 change (dropWhile white (c::s++[c])) with
   (if white c then dropWhile white (s++[c]) else c::s++[c]).
 rewrite W,L,back_join. split.
 - destruct (dropWhile white s);[discriminate|reflexivity].
 - change (reverseText [c]) with [c]. cbn [app dropWhile]. now rewrite W.
Qed.
Lemma trim_marks s : trim (58::s++[58])=58::s++[58].
Proof.
 change (trim (58::s++[58])) with (reverseText (leftTrim (reverseText ((58::s)++[58])))).
 rewrite back_join.
 change (leftTrim (reverseText [58]++reverseText (58::s))) with (reverseText [58]++reverseText (58::s)).
 now rewrite <-back_join,back_twice.
Qed.

Lemma protected_read s : trim (protectedTex s)=protectedTex s /\
 decodePayload (protectedTex s)=s.
Proof.
 unfold protectedTex. set (data:=attribute false false s).
 split.
 - rewrite app_assoc. change (prefix++data) with
     (58::103::117::105::100::97::110::99::101::45::116::101::120::45::118::49::58::data).
   apply trim_marks.
 - unfold decodePayload.
   assert (K:stripStart prefix (prefix++data++[58])=Some (data++[58])) by reflexivity.
   rewrite K,back_join. change (headIs (Nat.eqb 58) (reverseText [58]++reverseText data)) with true.
   rewrite length_app. cbn [length]. rewrite <-plus_n_Sm,<-plus_n_O.
   replace (S (length data)-1) with (length data) by (cbn;now destruct (length data)).
   rewrite keep_prefix. apply attribute_round_trip.
Qed.

Lemma inert_units m s : safeWire false s -> Body true m s.
Proof.
 induction s as [|c t IH];intro H;[constructor|].
 destruct H as [[_ [D [Q [L [R _]]]]] G].
 apply Head.
 - intro E. subst. discriminate.
 - intros _ E. subst. discriminate.
 - unfold stopsInline. now rewrite L,R;destruct m.
 - now apply IH.
Qed.
Lemma protected_body m s : Body true m (protectedTex s).
Proof.
 apply inert_units. unfold protectedTex.
 assert (K:safeWire false (attribute false false s++[58])).
 { pose proof (encoded_safe false false s) as H.
   generalize (attribute false false s) H. intros units U.
   induction units as [|c t IH];[repeat split;reflexivity|].
   destruct U. split;auto. }
 generalize (attribute false false s++[58]) K. intros suffix S.
 change (safeWire false (prefix++suffix)).
 do 17 (split;[repeat split;reflexivity|]). exact S.
Qed.

Definition faithful m s (answer:bool*Text) :=
 let '(d,p):=answer in blank p=false /\ usable d m p=true /\ decodePayload (trim p)=s.
Lemma protected_ok m s : faithful m s (true,protectedTex s).
Proof.
 unfold faithful. split;[reflexivity|]. split.
 - unfold usable,atEnd.
   assert (L:closeAt true m (protectedTex s++endToken true m)=Some (length (protectedTex s))).
   { pose proof (proj2 (supply_end (protected_body m s)) []) as H.
     now rewrite ScopeBoundaries.append_nil in H. }
   rewrite L,eq_refl_nat. now destruct m.
 - destruct (protected_read s) as [T D]. now rewrite T.
Qed.

Theorem writer_domain m separate force s :
 faithful m s (choice m separate force s).
Proof.
 unfold choice. destruct (needsProtection s force) eqn:N;[apply protected_ok|].
 destruct (plain_read _ _ N) as [B [T D]].
 set (body:=if separate then paddedLine s else s).
 assert (K:blank body=false /\ trim body=s).
 { unfold body. destruct separate;[|auto]. unfold paddedLine.
   destruct (trim_wrapper s 10 eq_refl B) as [X Y]. rewrite Y. auto. }
 destruct (nativeChoice m body) as [[d p]|] eqn:E;[|apply protected_ok].
 destruct (@native_choice _ _ _ _ E) as [U V].
 unfold faithful. destruct K as [Z R].
 destruct U as [->| ->].
 - rewrite R. auto.
 - destruct (trim_wrapper body 32 eq_refl Z) as [L A]. unfold pad. rewrite A,R. auto.
Qed.

Theorem writer_occurrence m s tail pre (outer:Text) :
 let raw:=formulaText m s in
 mathWidthAt (raw++tail)=Some (length raw) /\
 complete (shift (length outer) (object (length pre) (length pre+length raw)))
   ((outer++pre)++raw++tail) (outer++pre) raw tail.
Proof.
 pose proof (writer_domain m false (collisions false false s) s) as H.
 unfold formulaText,authored,spell. destruct (choice _ _ _ _) as [d p].
 destruct H as [B [U D]]. split.
 - now apply reparse.
 - apply translate_and_replace. now destruct d,m.
Qed.

Lemma peel d m p rest :
 firstn (length (candidate d m p)-mathWidth d m-mathWidth d m)
   (skipn (mathWidth d m) (candidate d m p++rest))=p.
Proof.
 assert (L:mathWidth d m=length (beginToken d m)) by now destruct d,m.
 assert (R:mathWidth d m=length (endToken d m)) by now destruct d,m.
 unfold candidate. rewrite !length_app,<-L,<-R,<-!app_assoc.
 rewrite sub_plus,Restriction.cancel_end,L,drop_prefix,keep_prefix. reflexivity.
Qed.
Lemma next_math refs prior d m p rest :
 blank p=false -> usable d m p=true ->
 nextToken refs prior (candidate d m p++rest)=
 take (length (candidate d m p)) (Equation m (decodePayload (trim p))).
Proof.
 intros B U.
 pose proof (@reparse d m p rest B U) as W.
 pose proof (peel d m p rest) as P.
 destruct (@opener_ok d m p rest B U) as [O _].
 destruct (@opener_is_recognized d m (p++endToken d m++rest) O) as [_ [M _]].
 assert (K:displayMath (peek (candidate d m p++rest))
                  (peek (skipn 1 (candidate d m p++rest)))=m).
 { unfold candidate. now rewrite <-!app_assoc. }
 set (wire:=candidate d m p++rest) in *.
 assert (Q:nextToken refs prior wire=readEquation (peek wire) (skipn 1 wire))
    by (unfold wire;now destruct d,m).
 assert (J:peek wire::skipn 1 wire=wire) by (unfold wire;now destruct d,m).
 assert (D:Nat.eqb (peek wire) 36=d) by (unfold wire;now destruct d,m).
 rewrite Q. unfold readEquation. rewrite J,D,K,W,P. reflexivity.
Qed.

(* No assumption that a delimiter was available, no observed payload
   supplied by the reader, and no assumption about the following token. *)
Theorem full_round_trip refs prior m separate force s rest :
 let wire:=spell m separate force s in
 nextToken refs prior (wire++rest)=take (length wire) (Equation m s).
Proof.
 pose proof (writer_domain m separate force s) as H.
 unfold spell. destruct (choice m separate force s) as [d p].
 destruct H as [B [U D]]. rewrite next_math by assumption. now rewrite D.
Qed.

Theorem unique_decode refs prior m separate force s rest n operation :
 let wire:=spell m separate force s in
 nextToken refs prior (wire++rest)=take n operation <->
 n=length wire /\ operation=Equation m s.
Proof.
 cbn zeta. rewrite full_round_trip. split;[intro H;injection H;auto|].
 intros [-> ->]. reflexivity.
Qed.
Print Assumptions writer_domain.
Print Assumptions writer_occurrence.
Print Assumptions full_round_trip.
Print Assumptions unique_decode.
Theorem source_to_write s w tail pre (outer:Text) :
  mathWidthAt s=Some w ->
  exists d m p r,
    recognised s w d m p r /\
    complete (shift (length outer) (object (length pre) (length pre+w)))
      ((outer++pre)++s) (outer++pre) (candidate d m p) r /\
    mathWidthAt (formulaText m p++tail)=Some (length (formulaText m p)).
Proof.
  intro H. apply source_exact in H as [d [m [p [r E]]]].
  exists d,m,p,r. split;[exact E|].
  destruct E as [-> [B [N [F ->]]]]. split.
  - apply translate_and_replace. now destruct d,m.
  - exact (proj1 (@writer_occurrence m p tail pre outer)).
Qed.
Print Assumptions source_to_write.
