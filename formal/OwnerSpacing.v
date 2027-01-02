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
