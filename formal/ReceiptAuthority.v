(* Independent authority bound. Only the input index can name source
   units. No export or candidate matching is consulted in this predicate. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Native NativeEdit Operations Rank Balance Damage
 Origins Pieces Lifetime Outside WriteState EditedProgram EditedBlocks
 ReceiptProgram ReceiptSelection ReceiptPublication.

Definition indexed v a z p q raw :=
 (exists line, replacesLine v a z p q line /\ raw=rawLine line) \/
 (exists line, firstHit a (lines v) line /\
    ((fenced line=false /\ raw=rawLine line) \/
     (fenced line=true /\ raw=enclosure line))) \/
 (exists g edge stored,
   tableAt v p=Some g /\ oldGrid v edge=Some stored /\
   gridRows g=rows stored /\ gridColumns g=columns stored /\
   raw=(lineOffset v (firstRow stored),lineOffset v (firstRow stored+rows stored+1)-1)).
Definition untouched v i :=
 forall a z p q raw, isGap v (retained v) 0 0 a z p q -> a<z \/ p<q ->
 indexed v a z p q raw -> fst raw<=i -> i<snd raw -> False.

Lemma grid_read v g b : resolveGrid v g=Some b ->
 exists edge stored,oldGrid v edge=Some stored /\
   gridRows g=rows stored /\ gridColumns g=columns stored /\
   extent b=(lineOffset v (firstRow stored),lineOffset v (firstRow stored+rows stored+1)-1).
Proof.
 unfold resolveGrid,frameRange.
 destruct (gridFirst g);[discriminate|].
 destruct (originalAt _ _) as [edge|];[|discriminate].
 destruct (originalAt _ _) as [bound|];[|discriminate].
 destruct (Nat.leb bound edge);[discriminate|].
 destruct (oldGrid v edge) as [stored|] eqn:O;[|discriminate].
 destruct (frameMismatch _ _) eqn:M;[discriminate|].
 destruct (Nat.leb _ _);[discriminate|].
 intro H. injection H as H. subst b. unfold frameMismatch in M.
 apply split_or in M as [X Y]. apply double_neg,eqb_true in X,Y.
 exists edge,stored. repeat split;congruence.
Qed.
Lemma row_read v line r q b : resolveRow v line r q=Some b ->
 (fenced line=false /\ extent b=rawLine line) \/
 (fenced line=true /\ extent b=enclosure line).
Proof.
 unfold resolveRow. cbv zeta. destruct (orb _ _);[discriminate|].
 destruct (rowBounds v line r q) as [[l h]|];[|discriminate].
 destruct (match l with 0=>Some 0|S k=>option_map S (originalAt (retained v) k) end) as [a|];
   [|discriminate].
 destruct (if Nat.eqb h (length (visible v)) then Some (length (baseline v))
           else originalAt (retained v) h) as [z|];[|discriminate].
 destruct (orb _ _);[discriminate|].
 unfold readSourceRange. destruct (fenced line).
 - destruct (readLine (lines v) a), (readLine (lines v) z);try discriminate.
   destruct (orb _ _);[discriminate|]. cbn [option_map]. intro H. injection H as H. subst.
   right. now split.
 - destruct (orb _ _);[discriminate|]. cbn [option_map]. intro H. injection H as H. subst.
   left. now split.
Qed.
Lemma index_only v a z p q b : selectOwner v a z p q=Some b ->
 indexed v a z p q (extent b).
Proof.
 unfold selectOwner. destruct (replacement _ _ _ _ _) as [c|] eqn:E.
 - intro H. injection H as H. subst c.
   destruct (proj1 (replacement_iff _ _ _ _ _ _) E) as [line [R B]].
   left. exists line. split;[exact R|now rewrite B].
 - unfold resolve. cbv zeta. destruct (orb _ _);[discriminate|]. intro K. right.
   destruct (tableAt _ _) as [g|] eqn:G.
   + right. destruct (grid_read _ _ _ K) as [edge [stored T]].
     exists g,edge,stored. auto.
   + destruct (readLine _ _) as [line|] eqn:I;[|discriminate].
     left. exists line. split;[apply lookup_iff,I|eapply row_read;exact K].
Qed.
Lemma untouched_safe v i : untouched v i -> protectedUnit v i.
Proof.
 intros T b [a [z [p [q [G [[N _] S]]]]]] [L R].
 exact (T a z p q (extent b) G N (index_only _ _ _ _ _ _ S) L R).
Qed.
Theorem keep_occurrences limit capacity cap repair r ticket d v attached negative doc rev stable rich emit dest :
 Reload.soundRoot d -> SourceCallProgram.hasLegacyFooter (content d)=false ->
 writePlan limit capacity cap repair r ticket d v attached negative doc rev stable rich emit=(true,dest) ->
 exists plan written,
 dest=Some (storeAt (bump cap ticket) (whole written rich (endingBasis d))) /\
 (forall i, i<length (content d) -> untouched v i ->
   exists j, relocate plan i=Some j /\ j<length written /\ get written j=get (content d) i) /\
 forall a b x y, a<b -> relocate plan a=Some x -> relocate plan b=Some y -> x<y.
Proof.
 intros D N H. destruct (publication _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D N H)
   as [bs [_ [_ [_ [_ [_ [_ [Result Safe]]]]]]]].
 exists (interpretation (content d) 0 (outputs emit bs)),(after (interpretation (content d) 0 (outputs emit bs))).
 split;[exact Result|]. split;[intros;apply Safe;auto using untouched_safe|apply ordered_positions].
Qed.
Print Assumptions index_only.
Print Assumptions keep_occurrences.
