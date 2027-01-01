(* Additional blank paragraphs between top-level owners. The surface
   uses exactly the decoder for ordinary paragraphs, tables and code.
   No additional parameter or hint is given to the decoder. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering NativeEdit StringEditor Rank Balance
 Selection Restriction Damage ScopeBoundaries ContainerProgram SourceLex
 FenceLexer OwnerSequence InlineOwners.
Require ParagraphProgram RowIntervals RawSource FencedCommand.
Definition Piece:=(nat*Entry)%type.
Definition feeds n:=copies n LF.
Fixpoint empty n (tail:list Decoded) :=
 match n with 0=>tail | S k=>Paragraph []::empty k tail end.
Fixpoint encode (xs:list Piece):Text:=
 match xs with
 | []=>[]
 | (n,e)::t=>feeds n++fragment (part e)++
     match t with []=>[] | (_,h)::_=>join (part e) (part h)++encode t end end.
Fixpoint content (xs:list Piece):list Decoded:=
 match xs with
 | []=>[]
 | (n,e)::t=>empty n (logical (part e)::content t) end.
Theorem break_count a b n:
 ParagraphProgram.between (blockKind a) (blockKind b) false 0 0 n=
 join a b++feeds n.
Proof.
 assert (J:join a b=LF::[LF]) by (destruct a,b;reflexivity).
 rewrite J. destruct n;[destruct a,b;reflexivity|].
 assert (P:forall k,ParagraphProgram.padding 0 k=feeds k).
 { induction k;[reflexivity|]. change (10::ParagraphProgram.padding 0 k=10::feeds k). now rewrite IHk. }
 unfold ParagraphProgram.between. rewrite P. reflexivity.
Qed.
Lemma occupied n a rest:empty n (a::rest)<>[].
Proof. destruct n;discriminate. Qed.
Theorem leading refs s items:decode refs s=Done items ->items<>[] ->
 forall n,decode refs (feeds n++s)=Done (empty n items).
Proof.
 intros D N n. induction n;[exact D|].
 change (decode refs (LF::(feeds n++s))=Done (Paragraph []::empty n items)).
 unfold decode in *. rewrite RowIntervals.physical_cons.
 change (seal refs (reduce refs (row [] Body)
   (decodeRows refs (RawSource.referenceRows beginScope (physical (feeds n++s)))))=
   Done (Paragraph []::empty n items)).
 unfold reduce. cbn [role original]. rewrite IHn.
 destruct items as [|h t];[contradiction|]. destruct n;reflexivity.
Qed.
Theorem round_trip refs xs:decode refs (encode xs)=Done (content xs).
Proof.
 induction xs as [|[n e] xs IH];[reflexivity|].
 cbn [encode content]. apply leading;[|discriminate].
 destruct xs as [|[m h] t].
 - rewrite append_nil. unfold decode. rewrite <- (append_nil (physical (fragment (part e)))).
   apply unit;[apply entry_closed|reflexivity].
 - unfold decode in *. rewrite physical_next. apply unit;[apply entry_closed|].
   change (resume (reduce refs (row [] Body) (decodeRows refs
     (RawSource.referenceRows beginScope (physical (encode ((m,h)::t))))))=Done (content ((m,h)::t))).
   exact (f_equal (fun st=>resume (match st with Done xs=>Separated xs|_=>Malformed end)) IH).
Qed.
Lemma size n xs:length (empty n xs)=n+length xs.
Proof. induction n;[reflexivity|]. cbn [empty length Nat.add]. now rewrite IHn. Qed.
Theorem distinguishes refs a b s items:
 decode refs s=Done items ->items<>[] ->
 decode refs (feeds a++s)=decode refs (feeds b++s) ->a=b.
Proof.
 intros D N. rewrite !(leading _ _ _ D N). intro E. injection E as E.
 apply (f_equal (@length _)) in E. rewrite !size in E.
 apply (f_equal (fun n=>n-length items)) in E. now rewrite !Restriction.cancel_end in E.
Qed.
Theorem conservative xs:
 encode (map (fun e=>(0,e)) xs)=InlineOwners.wire xs /\
 content (map (fun e=>(0,e)) xs)=InlineOwners.content xs.
Proof.
 unfold InlineOwners.wire,InlineOwners.content. induction xs as [|e xs IH];[now split|].
 destruct IH as [A B]. cbn [map encode content OwnerSequence.encode empty feeds copies app].
 rewrite A,B. now destruct xs.
Qed.
Print Assumptions round_trip.
Print Assumptions distinguishes.
