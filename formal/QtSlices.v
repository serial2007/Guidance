(* QTextDocument exposes payloads by block and structural units via
   characterAt. An editable document excludes its final native marker.
   There are no assumptions about Unicode scalar boundaries or widths. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations NativeEdit StringEditor Rank Balance
 Restriction GridHistory RefHistory QtSliceProgram.
Set Implicit Arguments.

Lemma scalar_loop n s : readChars n s=firstn n s.
Proof. revert s. induction n;intros [|c t];cbn;congruence. Qed.
Theorem any_chunk s pos n : chunk s pos n=selected s pos n.
Proof. unfold chunk,selected. destruct (Nat.leb _ _);[reflexivity|apply scalar_loop]. Qed.

Lemma mapped_take {A B} (f:A->B) n s :
 map f (firstn n s)=firstn n (map f s).
Proof. revert s. induction n;intros [|x xs];cbn;congruence. Qed.
Lemma mapped_drop {A B} (f:A->B) n s :
 map f (skipn n s)=skipn n (map f s).
Proof. revert s. induction n;intros [|x xs];cbn;auto. Qed.
Lemma mapped_join {A B} (f:A->B) l r :
 map f (l++r)=map f l++map f r.
Proof. induction l;cbn;congruence. Qed.
Lemma take_join x y n :
 firstn n ((x:Text)++y)=firstn n x++firstn (n-length x) y.
Proof. revert n. induction x;intros [|n];cbn;auto. now rewrite IHx. Qed.
Lemma drop_inside (x y:Text) n :
 n<=length x -> skipn n (x++y)=skipn n x++y.
Proof.
 revert x. induction n;intros [|x xs] H;try reflexivity;[inversion H|apply IHn,le_S_n,H].
Qed.
Lemma drop_later (x y:Text) n :
 length x<=n -> skipn n (x++y)=skipn (n-length x) y.
Proof.
 revert n. induction x;intros [|n] H;try reflexivity;[inversion H|apply IHx,le_S_n,H].
Qed.
Lemma tail_len n (x:Text) : length (skipn n x)=length x-n.
Proof. revert x. induction n;intros [|x xs];cbn;auto. Qed.
Lemma take_bound (x:Text) n : firstn (Nat.min (length x) n) x=firstn n x.
Proof. revert n. induction x;intros [|n];cbn;auto. now rewrite IHx. Qed.
Lemma leftover n k : n-Nat.min k n=n-k.
Proof. revert n. induction k;intros [|n];cbn;auto. Qed.

(* Block bodies contain no native paragraph separator. Frame markers,
   hard/soft breaks, NBSP, U+FFFC and arbitrary code units may occur.
   The correspondence with full capture uses only the delimiter rule. *)
Fixpoint validRows paragraph (bs:list Row) :=
 match bs with []=>True | (chars,_)::more=>
   map (unitAt paragraph) chars=chars /\ validRows paragraph more end.
Theorem scan_exact paragraph bs :
 validRows paragraph bs ->
 forall i n,walkRows paragraph bs i n=selected (map (unitAt paragraph) (wire bs)) i n.
Proof.
 intro V. induction bs as [|[s e] rest IH];intros i n.
 - unfold selected. now destruct i,n.
 - destruct V as [M V]. specialize (IH V). cbn [walkRows wire].
   rewrite mapped_join,M. cbn [map]. unfold selected.
   destruct (Nat.ltb (length s) i) eqn:B.
   + apply le_bool in B. change (s ++ unitAt paragraph e :: map (unitAt paragraph) (wire rest)) with (s ++ [unitAt paragraph e] ++ map (unitAt paragraph) (wire rest)). rewrite (app_assoc s [unitAt paragraph e]).
     rewrite drop_later;rewrite length_app;cbn [length];rewrite (comm (length s));[apply IH|exact B].
   + apply less_true in B. apply le_bool in B. rewrite drop_inside by exact B.
     rewrite any_chunk,take_join,leftover,<-tail_len.
     unfold selected. rewrite take_bound.
     destruct (n-length (skipn i s)) as [|k].
     * cbn [firstn]. generalize (firstn n (skipn i s));intro t. induction t;cbn;congruence.
     * now rewrite IH.
Qed.
Lemma truncate pos count n s :
 pos+count<=n -> selected (firstn n (s:Text)) pos count=selected s pos count.
Proof.
 unfold selected. revert n s. induction pos as [|pos IH];intros [|n] s L.
 - destruct count;[reflexivity|inversion L].
 - cbn [skipn]. revert n L s. induction count as [|k J];intros n H [|x xs];try reflexivity.
   cbn. destruct k;[reflexivity|]. destruct n;[inversion H;inversion H1|].
   f_equal. apply J,le_S_n,H.
 - inversion L.
 - destruct s;[reflexivity|apply IH,le_S_n,L].
Qed.
Theorem bounded_equals_bulk paragraph bs i n :
 validRows paragraph bs -> i+n<=length (wire bs)-1 ->
 boundedRead paragraph bs i n=selected (wholeRead paragraph bs) i n.
Proof.
 intros V B. unfold boundedRead,badSlice,wholeRead. rewrite mapped_take,truncate by exact B.
 apply le_bool,less_false in B. rewrite B. cbn [negb orb].
 destruct n;[reflexivity|apply scan_exact,V].
Qed.
Theorem no_terminal paragraph bs i n :
 length (wire bs)-1<i+n -> boundedRead paragraph bs i n=[].
Proof.
 intro L. apply le_bool in L. unfold boundedRead,badSlice,Nat.ltb.
 rewrite L. now destruct (Nat.eqb n 0).
Qed.
Print Assumptions scan_exact.
Print Assumptions bounded_equals_bulk.
Print Assumptions no_terminal.
