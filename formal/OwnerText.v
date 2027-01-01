(* Container recognition precedes the paragraph/read-reference pass.
   In particular a prose container may still hold an ATX heading, rule
   or definition. Neither its style nor its payload is a reader hint. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Selection Restriction Damage ScopeBoundaries SourceLex SourceBlocks ContainerProgram
 CodeSpanProgram EmphasisProgram RetainedRows.
Require ImageTarget TablePayload ParagraphProgram ParagraphWire SpanRow AnchorStream
 SourceMarkup CodePayload FenceProgram.
Definition row s:=physicalRow s Body [] [] s true false.
Definition classify s:=definitions 1 [ordinaryLine (row s)].
Definition ordinary s:=let l:=ordinaryLine (row s) in
 form l=Paragraph /\ candidate l []=None.
Lemma prose_read s:ordinary s ->classify s=[entry (row s) Paragraph s].
Proof.
 intros [K C]. unfold classify. cbn [definitions]. rewrite C.
 unfold ordinaryLine in K|-*. cbn [row wire SourceBlocks.payload] in K|-*.
 destruct (blank s);[discriminate|]. destruct (thematic s);[discriminate|].
 destruct (andb _ _);[discriminate|]. destruct (taskBox s) as [[m text]|].
 - reflexivity.
 - destruct (andb _ _);[discriminate|reflexivity].
Qed.
Lemma unchanged s u z:white u=false -> white z=false ->
 trim (u::s++[z])=u::s++[z].
Proof.
 intros A B. unfold trim,leftTrim. cbn [dropWhile]. rewrite A.
 change (reverseText (dropWhile white (reverseText ((u::s)++[z])))= (u::s)++[z]).
 rewrite ImageTarget.back_join.
 change (reverseText (dropWhile white (z::reverseText (u::s)))=(u::s)++[z]).
 cbn [dropWhile]. rewrite B.
 change (reverseText (reverseText [z]++reverseText (u::s))=(u::s)++[z]).
 now rewrite <-ImageTarget.back_join,ImageTarget.back_twice.
Qed.
Lemma tick_present m p s:
 any (Nat.eqb 96) (wrap m (writeCode p s))=true.
Proof.
 destruct (SpanRow.two_tick s p) as [t [X _]]. rewrite X.
 unfold wrap. rewrite !CodePayload.any_cat.
 destruct (any _ (deletion m)),(any _ (stars m));reflexivity.
Qed.
Lemma tick_not_rule tail:any (Nat.eqb 96) tail=true ->
 any (fun c=>negb (orb (Nat.eqb 42 c) (horizontal c))) tail=true.
Proof.
 induction tail as [|c t IH];[discriminate|]. cbn [any].
 destruct (Nat.eqb 96 c) eqn:C;[apply eqb_true in C;subst;reflexivity|].
 destruct (negb _);auto.
Qed.
Theorem span_prose m p s:ordinary (wrap m (writeCode p s)).
Proof.
 destruct (SpanRow.wrapped_edges m p s) as [c [t [E K]]]. pose proof (tick_present m p s) as P.
 rewrite E in P|-*. assert (W:white c=false) by (destruct K as [->|[-> | ->]];reflexivity).
 assert (R:thematic (c::t++[c])=false).
 { unfold thematic. rewrite unchanged by exact W.
   destruct K as [->|[-> | ->]];[reflexivity| |reflexivity].
   change (any (Nat.eqb 96) (t++[42])=true) in P.
   rewrite (tick_not_rule _ P). now destruct (Nat.leb 2 _). }
 unfold ordinary,ordinaryLine. cbn [row wire SourceBlocks.payload ancestors].
 rewrite R. destruct K as [->|[-> | ->]];split;reflexivity.
Qed.
Definition title n xs:=ParagraphProgram.heading n (AnchorStream.assemble xs).
Definition valid n xs:=1<=n /\ n<=6 /\
 RetainedRows.plain (AnchorStream.assemble xs)=true /\
 leftTrim (AnchorStream.assemble xs)=AnchorStream.assemble xs /\
 headIs (Nat.eqb 35) (reverseText (AnchorStream.assemble xs))=false.
Lemma trim_hash t:exists s,trim (35::t)=35::s.
Proof.
 unfold trim. change (exists s,reverseText (leftTrim (backwards t [35]))=35::s).
 rewrite ImageTarget.back_acc. generalize (reverseText t). intro xs.
 induction xs as [|x xs IH];[exists [];reflexivity|].
 change (exists s,reverseText (if white x then leftTrim (xs++[35]) else (x::xs)++[35])=35::s).
 destruct (white x);[exact IH|]. rewrite ImageTarget.back_join. now exists (reverseText (x::xs)).
Qed.
Theorem heading_read n xs:valid n xs ->
 classify (title n xs)=[entry (row (title n xs)) (Heading n) (AnchorStream.assemble xs)].
Proof.
 intros [A [B [_ [L _]]]]. unfold title. set (s:=AnchorStream.assemble xs) in *.
 assert (V:exists rest,ParagraphProgram.heading n s=35::rest).
 { destruct n;[inversion A|]. eexists;reflexivity. }
 destruct V as [rest V].
 assert (K:ordinaryLine (row (ParagraphProgram.heading n s))=
   entry (row (ParagraphProgram.heading n s)) (Heading n) s).
 { assert (T:thematic (ParagraphProgram.heading n s)=false).
   { rewrite V. unfold thematic. destruct (trim_hash rest) as [t ->]. reflexivity. }
   assert (P:leftTrim (ParagraphProgram.heading n s)=ParagraphProgram.heading n s) by (rewrite V;reflexivity).
   unfold ordinaryLine. cbn [row wire SourceBlocks.payload]. unfold blank. rewrite P,T.
   rewrite ParagraphWire.run_hashes,ParagraphWire.heading_title.
   unfold SourceLex.between. apply le_bool in A,B. rewrite A,B,V.
   change (entry (row (35::rest)) (Heading n) (leftTrim s)=entry (row (35::rest)) (Heading n) s).
   now rewrite L. }
 unfold classify. rewrite K. reflexivity.
Qed.

Theorem heading_shape n xs:valid n xs ->
 title n xs<>[] /\ RetainedRows.plain (title n xs)=true /\
 ContainerProgram.scan beginScope (title n xs)=
 view Prose (pos (title n xs) 0 0) beginScope.
Proof.
 intros [L [U [P _]]]. destruct n;[inversion L|].
 unfold title. split;[discriminate|]. split.
 - clear L U. induction n;[exact P|exact IHn].
 - unfold ParagraphProgram.heading. cbn [ParagraphProgram.repeatChar app].
   generalize (ParagraphProgram.repeatChar 35 n++32::AnchorStream.assemble xs).
   change (forall t:Text,ContainerProgram.scan beginScope (35::t)=view Prose (pos (35::t) 0 0) beginScope).
   intro t.
   assert (D:descend (length (35::t)) (pos (35::t) 0 0)=([],pos (35::t) 0 0)) by reflexivity.
   unfold ContainerProgram.scan. cbn [stay beginScope active parents kept position complete openingIndent].
   unfold freshScope. cbn [pendingText]. rewrite D. unfold ContainerProgram.token.
   cbn [deep pendingText spare countSpaces].
   assert (F:FenceProgram.readFence (35::t)=None).
   { destruct t as [|c t];[reflexivity|]. change (FenceProgram.nativeRow (35::FenceProgram.rowText (c::t))=None).
     now destruct (FenceProgram.rowText _) as [|u [|v tail]]. }
   rewrite F. reflexivity.
Qed.
Definition lineRule:Text:=45::45::[45].
Theorem ruler_read:classify lineRule=[entry (row lineRule) Rule []].
Proof. reflexivity. Qed.
Theorem ruler_shape:ContainerProgram.scan beginScope lineRule=view Prose (pos lineRule 0 0) beginScope.
Proof. reflexivity. Qed.
Print Assumptions span_prose.
Print Assumptions heading_read.
Print Assumptions ruler_read.
