(* The native loop runs over already issued and ordered inputs. Payload
   never contributes a cut. Full original coordinates and the evolving
   private spelling have different bases, even with zero-width grants. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native Operations Rendering StringEditor NativeEdit
 Selection Rank Balance Restriction Damage IndexedRows Pieces Reload Lifetime WriteState
 WriteExec WriteCommit MiddleProgram Gap Middle RankSplice SourceCall SourceCallProgram
 GapProgram SparseReplay IntermediateSeams.
Require BlockCommit Outside ReceiptSelection.

Lemma actual_trim left old wire right notes a :
 fst (trim (left++old++right) notes (length left) a old wire)=left++wire++right.
Proof.
 pose proof (splits old wire) as K.
 destruct (spell old wire) as [[[l x] y] r] eqn:F.
 destruct K as [A [B M]]. unfold trim. rewrite M,A,B,copy_exact.
 destruct x as [|c x],y as [|e y];[reflexivity| | |];cbn [length Nat.eqb negb orb fst]; rewrite <-!app_assoc;rewrite trimmed_write;now rewrite <-!app_assoc.
Qed.

Lemma capacity_step (left old wire right:Text) cap :
 length (left++old++right)<=cap ->length (left++wire++right)<=cap ->
 spliceable (length (left++old++right)) (length left) (length old) (length wire) cap=true.
Proof.
 intros L U. apply capacity. split;[exact L|]. rewrite !length_app,sub_plus.
 split;[apply plus_left|]. split;[apply plus_left|].
 rewrite cancel_middle,<-assoc,(comm (length right)). now rewrite !length_app in U.
Qed.
Lemma base_at (original left old right:Text) a :
 length original=a+length (old++right) ->
 pieceBase (length original) (length (left++old++right)) a=length left.
Proof. intro L. unfold pieceBase. rewrite L,sub_plus,length_app,cancel_end. reflexivity. Qed.

Fixpoint plan old x (xs:list Input) :=
 match xs with
 | []=>Tail (skipn x old)
 | i::t=>let a:=first i in let z:=past i in
   Change (selected old x (a-x)) (selected old a (z-a)) (value i) (plan old z t)
 end.
Fixpoint authorizedInputs old ticket x xs :=
 match xs with
 | []=>x<=length old
 | i::t=>let a:=first i in let z:=past i in
    x<=a /\ a<=z /\ z<=length old /\ seam old a=true /\ seam old z=true /\
    unchanged ticket (current i) /\ authorizedInputs old ticket z t
 end.
Lemma recovers old ticket xs : forall x,
 authorizedInputs old ticket x xs ->before (plan old x xs)=skipn x old.
Proof.
 induction xs as [|i t IH];intros x G;[reflexivity|].
 destruct G as [A [B [_ [_ [_ [_ T]]]]]]. cbn [plan before].
 rewrite (IH _ T). pose proof (concat_skipn old x (first i-x)) as L.
 pose proof (concat_skipn old (first i) (past i-first i)) as R.
 rewrite (count_gap A) in L. rewrite (count_gap B) in R. now rewrite <-R,<-L.
Qed.

Definition finished ticket doc target tx :=
 issued tx=ticket /\ WriteState.basis tx=doc /\ valid tx=true /\ staged tx=true /\
 nativeCommit (content doc) (pending tx)=Some target /\ privateTree tx=target.
Lemma piece_step old x a z front wire cap :
 x<=a -> a<=z -> z<=length old ->
 let keep:=selected old x (a-x) in let gone:=selected old a (z-a) in
 let piece:=front++skipn x old in let base:=pieceBase (length old) (length piece) a in
 length piece<=cap -> length ((front++keep)++wire++skipn z old)<=cap ->
 base=length (front++keep) /\
 spliceable (length piece) base (z-a) (length wire) cap=true /\
 forall notes,fst (trim piece notes base a gone wire)=
                 (front++keep++wire)++skipn z old.
Proof.
 intros X A Z keep gone piece base H T.
 assert (G:length gone=z-a).
 { unfold gone. apply selected_size. rewrite (count_gap A). now apply le_bool. }
 assert (P:piece=(front++keep)++gone++skipn z old).
 { unfold piece,gone,keep. rewrite <-app_assoc.
   pose proof (concat_skipn old x (a-x)) as E. rewrite (count_gap X) in E.
   pose proof (concat_skipn old a (z-a)) as F. rewrite (count_gap A) in F.
   now rewrite <-F,<-E. }
 assert (B:base=length (front++keep)).
 { unfold base. rewrite P. apply base_at. rewrite length_app,G,consumed by now apply le_bool.
   rewrite assoc,(count_gap A),(count_gap Z). reflexivity. }
 split;[exact B|]. rewrite B,P in *.
 split.
 - rewrite <-G. now apply capacity_step.
 - intro notes. rewrite actual_trim. now rewrite <-!app_assoc.
Qed.

Theorem complete cap ticket doc xs : forall cursor front notes,
 let old:=content doc in let p:=plan old cursor xs in
 authorizedInputs old ticket cursor xs ->
 length (front++skipn cursor old)<=cap ->length front+peak p<=cap ->
 exists tx,assemble cap ticket doc xs cursor front (front++skipn cursor old) notes=Some tx /\
     finished ticket doc (front++after p) tx.
Proof.
 induction xs as [|i t IH];intros x front notes old p G L H.
 - eexists. split;[reflexivity|]. repeat split.
 - destruct G as [X [A [Z [S [E [U T]]]]]].
   set (a:=first i) in *. set (z:=past i) in *.
   set (keep:=selected old x (a-x)).
   set (q:=plan old z t).
   change (length front+(length keep+length (value i)+Nat.max (length (before q)) (peak q))<=cap) in H.
   rewrite !assoc,max_size in H. destruct H as [M N].
   assert (Fit:length ((front++keep)++value i++skipn z old)<=cap).
   { pose proof (recovers _ _ _ _ T) as K. fold q in K.
     rewrite <-K,!length_app,!assoc. exact M. }
   destruct (piece_step old x a z front (value i) cap X A Z L Fit) as [B [Room Store]].
   assert (Fresh:isCurrent (touch ticket doc) true true (current i)=true).
   { apply current_iff. exact (conj U (conj eq_refl eq_refl)). }
   assert (Perm:permits x (length old) a (z-a)=true).
   { unfold permits. apply andb_iff. split.
     - apply andb_iff. split;apply le_bool;[exact X|exact (trans A Z)].
     - apply suffix_fits. rewrite (count_gap A). now apply le_bool. }
   cbn [assemble]. fold old a z. rewrite Fresh,Room.
   rewrite (less_false _ _ (proj1 (le_bool _ _) A)),(less_false _ _ (proj1 (le_bool _ _) Z)).
   cbn [negb orb]. unfold nativeReplace at 1.
   rewrite Perm,S,(count_gap A),E. cbn [negb].
   fold keep. destruct (trim _ _ _ _ _ _) as [piece changes] eqn:R.
   specialize (Store notes). rewrite R in Store. cbn [fst] in Store. subst piece.
   assert (V:length ((front++keep++value i)++skipn z old)<=cap).
   { rewrite <-!app_assoc. rewrite <-!app_assoc in Fit. exact Fit. }
   assert (W:length (front++keep++value i)+peak q<=cap).
   { now rewrite !length_app,!assoc. }
   destruct (IH z (front++keep++value i) changes T V W) as [tx [D F]].
   exists tx. split;[exact D|]. unfold p. cbn [plan after]. fold a z keep q.
   rewrite <-!app_assoc in F. exact F.
Qed.

Lemma ready_commit ceiling repair obs ticket doc target tx rich :
 finished ticket doc target tx ->hasLegacyFooter (content doc)=false ->
 unchanged ticket (atStart obs) ->unchanged ticket (atSwap obs) ->
 doCommit ceiling repair obs tx rich=replaceRoot ceiling ticket (whole target rich (endingBasis doc)).
Proof.
 intros [I [B [V [S [N T]]]]] F X Y.
 assert (A:isCurrent tx (valid tx) (staged tx) (atStart obs)=true).
 { apply current_iff. rewrite I. auto. }
 assert (Z:liveAt tx (atSwap obs)=true).
 { unfold liveAt. rewrite I. destruct (atSwap obs);[|contradiction].
   destruct (SourceCall.equalTicket _ _);[reflexivity|]. unfold unchanged in Y. congruence. }
 unfold doCommit. rewrite A. unfold doAssemble. rewrite S,B,N,T.
 rewrite BlockCommit.no_footer by exact F. cbn [negb orb].
 rewrite publish_exact by reflexivity. rewrite Z. unfold installSpec. now rewrite I,B.
Qed.

Definition nextText doc xs:=after (plan (content doc) 0 xs).
Theorem publication cap ceiling repair obs ticket doc xs rich :
 soundRoot doc ->hasLegacyFooter (content doc)=false ->
 authorizedInputs (content doc) ticket 0 xs ->
 length (content doc)<=cap ->peak (plan (content doc) 0 xs)<=cap ->
 unchanged ticket (atStart obs) ->unchanged ticket (atSwap obs) ->
 publishGaps cap ceiling repair obs ticket doc xs rich=
 Some (replaceRoot ceiling ticket (whole (nextText doc xs) rich (endingBasis doc))).
Proof.
 intros Root F G L H X Y. unfold publishGaps.
 destruct (complete cap ticket doc xs 0 [] [] G L H) as [tx [E T]].
 unfold soundRoot in Root. rewrite Root. cbn [app skipn] in E. rewrite E.
 f_equal. exact (ready_commit _ _ _ _ _ _ _ _ T F X Y).
Qed.

Lemma current_checks cap ticket doc xs : forall cursor front piece notes tx,
 assemble cap ticket doc xs cursor front piece notes=Some tx ->
 forall i,ReceiptSelection.member i xs ->unchanged ticket (current i).
Proof.
 induction xs as [|h t IH];intros cursor front piece notes tx H i M;[contradiction|].
 cbn [assemble] in H.
 destruct (isCurrent _ _ _ _) eqn:A;[|discriminate].
 destruct M as [->|M];[apply current_iff in A; exact (proj1 A)|].
 cbn [negb] in H. destruct (orb _ _) in H;[discriminate|].
 destruct (spliceable _ _ _ _ _) in H;[|discriminate].
 destruct (nativeReplace _ _ _ _ _) as [[pos p]|] in H;[|discriminate].
 destruct (trim _ _ _ _ _ _) in H. exact (IH _ _ _ _ _ H i M).
Qed.

Theorem no_stale_append cap ceiling repair obs ticket doc xs rich i :
 ReceiptSelection.member i xs -> ~unchanged ticket (current i) ->
 publishGaps cap ceiling repair obs ticket doc xs rich=None.
Proof.
 intros M Stale. unfold publishGaps.
 destruct (assemble _ _ _ _ _ _ _ _) as [tx|] eqn:H;[|reflexivity].
 exfalso. apply Stale. exact (current_checks _ _ _ _ _ _ _ _ _ H i M).
Qed.
Print Assumptions complete.
Print Assumptions publication.
Print Assumptions no_stale_append.
