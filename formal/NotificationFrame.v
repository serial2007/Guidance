(* Qt promises the unchanged prefix and suffix of the native damage
   interval. It does NOT promise either wing of a narrower input. The
   latter are read from the two documents by the generated guards. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender StringEditor Operations Rank Balance Selection
 Native NativeEdit Kernel Damage Restriction IndexedRows SparseReplay InputMethod
 PlanProgram IMEProgram QtSliceProgram QtSlices DeliveryProgram.
Set Implicit Arguments.

Definition outside (old fresh:Text) pos take put :=
 firstn pos old=firstn pos fresh /\
 skipn (pos+take) old=skipn (pos+put) fresh.
Definition within (old fresh:Text) pos take put :=
 pos+take<=length old /\ pos+put<=length fresh.
Lemma notice_bound n pos count :
 pos<=n -> pos+noticeUnits (n-pos) count<=n.
Proof.
 intro P. unfold noticeUnits. destruct (Nat.leb count (n-pos)) eqn:K.
 - apply le_bool,add_within;[apply le_bool,P|assumption].
 - rewrite count_gap by exact P. constructor.
Qed.
Theorem actual_bounds old fresh pos take put a b :
 nativeExtent (Some (length old)) (Some (length fresh)) (Some pos) (Some take) (Some put)=Some (a,b) ->
 within old fresh pos a b.
Proof.
 unfold nativeExtent. destruct (Nat.ltb (length old) pos) eqn:X;[discriminate|].
 destruct (Nat.ltb (length fresh) pos) eqn:Y;[discriminate|].
 repeat match goal with |- context [if negb ?x then _ else _] => destruct (negb x);[discriminate|] end.
 intro E. injection E as E D. subst. split;apply notice_bound,le_bool,less_true;assumption.
Qed.
Lemma prefix_two n m s :
 firstn (n+m) s=firstn n (s:Text)++selected s n m.
Proof.
 unfold selected. revert s. induction n;intros [|x xs];cbn;auto.
 - destruct m;reflexivity.
 - now rewrite IHn.
Qed.
Lemma join_target s pos count :
 firstn pos s++selected s pos count++skipn (pos+count) s=s.
Proof. rewrite app_assoc,<-prefix_two,take_drop. reflexivity. Qed.
Lemma suffix_two s pos count :
 skipn pos s=selected s pos count++skipn (pos+count) s.
Proof.
 unfold selected. replace (skipn (pos+count) s) with (skipn count (skipn pos s)).
 - symmetry;apply take_drop.
 - revert s. induction pos;intros [|x xs];try reflexivity;[now destruct count|apply IHpos].
Qed.
Theorem exact_write old fresh pos take put :
 outside old fresh pos take put ->
 splice old pos take (selected fresh pos put)=fresh.
Proof.
 intros [L R]. unfold splice. rewrite L,R. apply join_target.
Qed.
Lemma unit_agreement old fresh a b count :
 equalSlice (selected old) (selected fresh) a b count=true ->
 selected old a count=selected fresh b count.
Proof.
 unfold equalSlice. destruct count;[reflexivity|].
 cbn [Nat.eqb]. destruct (length _) as [|n];[discriminate|].
 destruct (Nat.eqb _ _);[|discriminate].
 destruct (sameText _ _);congruence.
Qed.
Lemma discard a b : orb a b=false -> a=false /\ b=false.
Proof. destruct a,b;intuition discriminate. Qed.
Lemma kept b : negb b=false -> b=true.
Proof. now destruct b. Qed.
Definition proofOfWings old fresh c pos n k :=
 let l:=position c-pos in let r:=n-l-removed c in
 pos+l=position c /\ n=l+removed c+r /\ k=l+added c+r /\
 selected old pos l=selected fresh pos l /\
 selected old (position c+removed c) r=selected fresh (position c+added c) r.
Lemma widths n l m : l+m<=n -> n=l+m+(n-l-m).
Proof.
 intro H. assert (P:l<=n) by (eapply trans;[apply plus_left|exact H]).
 pose proof (strip_base l m (n-l)) as F.
 assert (M:m<=n-l) by (apply F;rewrite count_gap by exact P;exact H).
 rewrite <-assoc, (count_gap M),(count_gap P). reflexivity.
Qed.
Theorem wings old fresh c pos n k plan :
 retained (equalSlice (selected old) (selected fresh)) c pos n k plan=true ->
 proofOfWings old fresh c pos n k.
Proof.
 unfold retained,proofOfWings. cbv zeta.
 destruct (orb _ _) eqn:G;[discriminate|]. intro H.
 apply discard in G as [G R]. apply discard in G as [G L].
 apply discard in G as [G E]. apply discard in G as [P Q].
 apply kept,unit_agreement in R,L. apply kept,eqb_true in E.
 apply less_true,le_bool in P,Q.
 split;[apply count_gap,P|]. split;[apply widths,Q|]. auto.
Qed.
Theorem narrowed old fresh c pos n k plan :
 within old fresh pos n k -> outside old fresh pos n k ->
 retained (equalSlice (selected old) (selected fresh)) c pos n k plan=true ->
 within old fresh (position c) (removed c) (added c) /\
 outside old fresh (position c) (removed c) (added c).
Proof.
 intros [O N] [L R] G. destruct (wings old fresh c pos n k plan G) as [P [X [Y [A B]]]].
 set (r:=n-(position c-pos)-removed c) in *.
 rewrite X,!assoc,P in O,R. rewrite Y,!assoc,P in N,R.
 split.
 - split;[eapply trans;[apply plus_left|exact O]|eapply trans;[apply plus_left|exact N]].
 - split.
   + rewrite <-P,!prefix_two,L,A. reflexivity.
   + rewrite (suffix_two old _ r),(suffix_two fresh _ r),B,R. reflexivity.
Qed.

(* The single contiguous case includes unbound edits, exact receipts,
   widened layout notifications and independent terminal markers. *)
Theorem real_capture paragraph rows old pos reported inserted n k c :
 let fresh:=wholeRead paragraph rows in
 validRows paragraph rows ->
 nativeExtent (Some (length old)) (Some (length fresh)) (Some pos) (Some reported) (Some inserted)=Some (n,k) ->
 outside old fresh pos n k ->
 retained (equalSlice (selected old) (selected fresh)) c pos n k None=true ->
 splice old (position c) (removed c)
   (boundedRead paragraph rows (position c) (added c))=fresh.
Proof.
 intros fresh V E O H.
 pose proof (actual_bounds old fresh pos reported inserted E) as D.
 destruct (@narrowed old fresh c pos n k None D O H) as [[_ N] F].
 rewrite bounded_equals_bulk;[apply exact_write,F|exact V|].
 unfold fresh,wholeRead in N.
 assert (M:forall (s:Text),length (map (unitAt paragraph) s)=length s).
 { induction s;cbn;congruence. }
 rewrite M in N. rewrite Reload.keep_length in N;[assumption|].
 apply le_bool,InputMethod.decrease.
Qed.
Print Assumptions actual_bounds.
Print Assumptions narrowed.
Print Assumptions real_capture.
