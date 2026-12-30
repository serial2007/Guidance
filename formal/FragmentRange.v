(* A source-independent model of QTextBlock's UTF-16 cursor convention.
   Paragraph and character properties are carried independently. In
   particular two equal strings can have different formats at every cut. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor RefHistory FragmentState FragmentProgram.
Set Implicit Arguments.

Definition middle b rest := map Ink (letters b) ++ tape rest.
Definition saved rank b rest replacing anchor point :=
 snapshot rank (S (length rest)) replacing anchor point (paragraph b) (initial b)
          (middle b rest) (length (middle b rest)).
Lemma tape_append xs ys : tape (xs++ys)=tape xs++tape ys.
Proof.
 induction xs as [|x xs IH];[reflexivity|].
 cbn [app tape]. now rewrite IH,app_assoc.
Qed.
Lemma ink_count xs : length (map Ink xs)=length xs.
Proof. induction xs;cbn;congruence. Qed.
Lemma block_size h t : length (tape (h::t))=blockLength h+length (tape t).
Proof.
 cbn [tape length]. rewrite length_app,ink_count. reflexivity.
Qed.
Lemma lookup_suffix pre xs n :
 readBlock (pre++xs) (length pre+n)=readBlock xs n.
Proof. induction pre;[reflexivity|exact IHpre]. Qed.
Lemma position_suffix pre xs n :
 blockPosition (pre++xs) (length pre+n)=length (tape pre)+blockPosition xs n.
Proof.
 induction pre as [|h pre IH];[reflexivity|].
 rewrite block_size. cbn [app length Nat.add blockPosition]. rewrite IH,assoc. reflexivity.
Qed.
Lemma final_position rest : forall h post,
 exists last,readBlock (h::rest++post) (length rest)=Some last /\
  blockPosition (h::rest++post) (length rest)+blockLength last=length (tape (h::rest)).
Proof.
 induction rest as [|b rest IH];intros h post.
 - exists h. split;[reflexivity|]. rewrite block_size. cbn [tape length]. now rewrite <-plus_n_O.
 - destruct (IH b post) as [u [R H]]. exists u. split;[exact R|].
   rewrite block_size. cbn [app length blockPosition] in H |- *. now rewrite <-assoc,H.
Qed.
Lemma zero_sub n : n-0=n. Proof. destruct n;reflexivity. Qed.
Lemma rank_window pre h rest post :
 nativeRange (pre++h::rest++post) (length pre) (S (length rest))=
 Some (h,length (tape pre),length (tape pre)+length (middle h rest)).
Proof.
 unfold nativeRange,lastIndex.
 replace (length pre+S (length rest)-1) with (length pre+length rest)
   by (rewrite <-plus_n_Sm;apply eq_sym,zero_sub).
 destruct (final_position rest h post) as [last [L P]].
 rewrite (lookup_suffix pre _ (length rest)), L.
 pose proof (lookup_suffix pre (h::rest++post) 0) as A.
 pose proof (position_suffix pre (h::rest++post) 0) as B.
 rewrite <-plus_n_O in A,B. rewrite A. cbn [readBlock blockPosition] in B |- *.
 rewrite <-plus_n_O in B. rewrite B,position_suffix,<-assoc,P.
 change (length (tape (h::rest))) with (S (length (middle h rest))).
 rewrite <-plus_n_Sm. now replace (S (length (tape pre)+length (middle h rest))-1)
     with (length (tape pre)+length (middle h rest)) by (apply eq_sym,zero_sub).
Qed.
Lemma wire_window pre h rest post :
 tape (pre++h::rest++post)=tape pre++Header (paragraph h) (initial h)::(middle h rest++tape post).
Proof.
 rewrite tape_append. cbn [tape]. unfold middle. now rewrite tape_append,app_assoc.
Qed.
Lemma get_slice (a x z:Tape) h :
 fragmentCells (a++h::(x++z)) (length a) (length a+length x)=x.
Proof.
 unfold fragmentCells. rewrite sub_plus.
 replace (S (length a)) with (length (a++[h])) by
   (rewrite length_app;cbn [length];rewrite <-plus_n_Sm,<-plus_n_O;reflexivity).
 change (h::(x++z)) with ([h]++(x++z)). rewrite app_assoc,read_after,read_prefix. reflexivity.
Qed.

Theorem captured_fragment pre h rest post m a p :
 nativeCapture (pre++h::rest++post) (length pre) a p (S (length rest)) m=
 Some (saved (length pre) h rest m a p).
Proof.
 unfold nativeCapture. now rewrite rank_window,wire_window,get_slice,sub_plus.
Qed.

Lemma erase_end (a x z:Tape) h :
 skipn (S (length a+length x)) (a++h::(x++z))=z.
Proof.
 change (h::(x++z)) with ((h::x)++z). rewrite app_assoc.
 replace (S (length a+length x)) with (length (a++h::x)) by
    (rewrite length_app;cbn [length];now rewrite <-plus_n_Sm).
 apply read_after.
Qed.

Theorem restore_fragment pre old oldTail live liveTail post a p :
 nativeRestore (pre++live::liveTail++post)
    (saved (length pre) old oldTail (S (length liveTail)) a p) false=
 Some (tape (pre++old::oldTail++post)).
Proof.
 unfold nativeRestore,saved. cbn [firstRank consume]. rewrite rank_window.
 cbn [savedCells savedInitial savedParagraph negb].
 rewrite (wire_window pre live),read_prefix,erase_end,(wire_window pre old).
 unfold middle. destruct (map Ink (letters old)++tape oldTail);reflexivity.
Qed.

Theorem inverse_fragment pre old oldTail live liveTail post a p liveA liveP :
 nativeInverse (pre++live::liveTail++post)
   (saved (length pre) old oldTail (S (length liveTail)) a p) liveA liveP=
 Some (saved (length pre) live liveTail (S (length oldTail)) liveA liveP).
Proof. apply captured_fragment. Qed.

Print Assumptions rank_window.
Print Assumptions captured_fragment.
Print Assumptions restore_fragment.
Print Assumptions inverse_fragment.
