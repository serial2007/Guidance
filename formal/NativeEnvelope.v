(* Factor any accepted native damage, including an independently reported
   final marker on either side. No parameter guesses where the suffix
   starts, whether a marker was present, or how wide either wing is. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering Kernel Native NativeEdit
 StringEditor Restriction Rank Balance Selection SparseReplay NotificationFrame
 PlanProgram DeliveryProgram Notice QtCollateral QtNotification.
Set Implicit Arguments.

Lemma strip_equal a b c : a+b=a+c -> b=c.
Proof. intro E. now rewrite <-(sub_plus a b),E,sub_plus. Qed.

Lemma terminal_count available reported :
 noticeFits available reported=true ->
 let take:=noticeUnits available reported in
 exists marker, reported=notified take marker /\
                (marker=true -> take=available).
Proof.
 unfold noticeFits,noticeUnits. intro E.
 destruct (Nat.leb reported available) eqn:H.
 - exists false. split;[reflexivity|discriminate].
 - exists true. split;[|reflexivity].
   destruct reported as [|n];[discriminate|]. change (Nat.ltb n available=false) in H. apply less_true,le_bool in H.
   cbn [Nat.eqb Nat.sub] in E.
   assert (Z:n-0=n) by now destruct n. rewrite Z in E.
   apply le_bool in E. unfold notified. f_equal. now apply both_way.
Qed.

Lemma beyond a b k : a+b<=k -> a<=k-b.
Proof.
 intro H. rewrite (comm a b) in H.
 apply le_bool in H. apply le_bool. exact (suffix_fits _ _ _ H).
Qed.

Lemma one_side size pos take :
 pos+take<=size -> size=pos+take+(size-take-pos).
Proof.
 intro B. rewrite (comm pos take),<-assoc,(count_gap (@beyond _ _ _ B)).
 assert (H:take<=size) by (rewrite comm in B;eapply trans;[apply plus_left|exact B]).
 now rewrite (count_gap H).
Qed.

Theorem shape old fresh p reported inserted n k :
 nativeExtent (Some (length old)) (Some (length fresh)) (Some p)
              (Some reported) (Some inserted)=Some (n,k) ->
 exists tail left right,
    length (old:Text)=p+n+tail /\ length (fresh:Text)=p+k+tail /\
    reported=notified n left /\ inserted=notified k right /\
    (left=true -> tail=0) /\ (right=true -> tail=0).
Proof.
 intro H. destruct (actual_bounds old fresh p reported inserted H) as [O N].
 unfold nativeExtent in H.
 destruct (Nat.ltb (length old) p) eqn:P;[discriminate|].
 destruct (Nat.ltb (length fresh) p) eqn:Q;[discriminate|].
 destruct (noticeFits _ reported) eqn:F;[|discriminate].
 destruct (noticeFits _ inserted) eqn:G;[|discriminate].
 cbn [negb] in H. destruct (Nat.eqb _ _) eqn:E;[|discriminate].
 injection H as H J. rewrite H,J in E. apply eqb_true in E.
 destruct (terminal_count _ _ F) as [l [A L]].
 destruct (terminal_count _ _ G) as [r [B R]].
 rewrite H in A,L. rewrite J in B,R.
 exists (length old-n-p),l,r. split;[exact (@one_side _ _ _ O)|].
 split;[rewrite E;exact (@one_side _ _ _ N)|]. split;[exact A|]. split;[exact B|].
 assert (T:forall size x,p<=size -> x=size-p -> size-x-p=0).
 { intros size x W ->. rewrite <- (count_gap W).
   rewrite sub_plus,cancel_end. clear. induction p;auto. }
 split.
 - intro M. apply T;[apply le_bool,less_true,P|auto].
 - intro M. rewrite E. apply T;[apply le_bool,less_true,Q|auto].
Qed.

(* The narrowed receipt may carry independent changes on either side.
   First identify the actual envelope; then separate the ownership of
   the center from a delivery with collateral edits. *)
Definition narrowedShape c p n k :=
  let l:=position c-p in let r:=n-l-removed c in
  p+l=position c /\ n=l+removed c+r /\ k=l+added c+r.

Theorem restrict_shape limit lo hi p n k a x y next :
 nativeRestrict limit (Some lo) (Some hi) (Some p) (Some n) (Some k)=Some (a,x,y,next) ->
 narrowedShape (receipt a x y) p n k.
Proof.
 unfold nativeRestrict.
 destruct (Nat.ltb hi lo) eqn:L;[discriminate|]. apply less_true in L.
 destruct (Nat.ltb limit hi),(Nat.ltb limit (p+n));try discriminate.
 destruct (nativeOutside _ _ _ _ _) as [d|] eqn:D;[|discriminate].
 destruct (@correct_at _ _ _ _ _ _ L D) as [_ [T U]].
 unfold nativeReceipt. destruct (spliceable _ _ _ _ _);[|discriminate].
 intro E. injection E as E X Y Z. subst a x y next.
 unfold narrowedShape. cbn [position removed added].
 assert (M:p<= (if Nat.eqb d 0 then p else lo) /\
           ((if Nat.eqb d 0 then p else lo)-p)<=d).
 { unfold nativeOutside in D.
   destruct (permits _ _ _ _) eqn:W.
   - injection D as D. subst d. split;[constructor|].
     assert (K:forall i,i-i=0) by (induction i;auto). rewrite K. constructor.
   - destruct (Nat.ltb lo p) eqn:A;[discriminate|].
     destruct (Nat.ltb (p+n) hi) eqn:B;[discriminate|].
     destruct (Nat.ltb k _) eqn:C;[discriminate|]. injection D as D. subst d.
     apply less_true in A,B.
     destruct (Nat.eqb _ 0);split;try constructor;try (now apply le_bool).
     + assert (K:forall i,i-i=0) by (induction i;auto). rewrite K. apply le_0_n.
     + apply le_bool. apply suffix_fits.
       rewrite comm.
       assert (F:p+((lo-p)+(hi-lo))<=p+n).
       { rewrite assoc,(split_order _ _ A),(split_order _ _ L). now apply le_bool. }
       apply strip_base in F. now apply le_bool. }
 destruct M as [A B]. set (left:=(if Nat.eqb d 0 then p else lo)-p) in *.
 split;[apply count_gap,A|].
 apply le_bool in T,U.
 assert (Eq:forall m,d<=m -> m=left+(m-d)+(d-left)).
 { intros m W. rewrite <-assoc,(comm (m-d)),assoc,(count_gap B). symmetry. apply count_gap,W. }
 assert (Cut:n-left-(n-d)=d-left).
 { generalize (Eq n T). generalize (n-d). intros q E. now rewrite E,<-assoc,!sub_plus. }
 rewrite Cut. split;apply Eq;assumption.
Qed.
Print Assumptions shape.
Print Assumptions restrict_shape.

Require Import SourceCall IndexedRows.

Lemma collateral_equal old fresh a b width :
 a+width<=length old -> b+width<=length fresh ->
 equalSlice (selected old) (selected fresh) a b width=
 silent (changes (selected old a width) (selected fresh b width)).
Proof.
 intros L R. apply le_bool in L,R.
 pose proof (selected_size old a width L) as M.
 pose proof (selected_size fresh b width R) as N.
 assert (S:length (selected old a width)=length (selected fresh b width)) by congruence.
 pose proof (no_extra _ _ S) as T.
 unfold equalSlice. rewrite N,self_equal.
 destruct (Nat.eqb width 0) eqn:W.
 - apply eqb_true in W. subst. reflexivity.
 - destruct (sameText _ _) as [H|H].
   + symmetry;now apply T.
   + destruct (silent _) eqn:E;[|reflexivity]. exfalso. apply H. now apply T.
Qed.

Definition quiet old fresh p n a x y :=
 let l:=a-p in let r:=n-l-x in
 andb (silent (changes (selected old p l) (selected fresh p l)))
      (silent (changes (selected old (a+x) r) (selected fresh (a+y) r))).

Theorem real_wings old fresh p n k a x y :
 within old fresh p n k ->
 narrowedShape (receipt a x y) p n k ->
 retained (equalSlice (selected old) (selected fresh)) (receipt a x y) p n k None =
 quiet old fresh p n a x y.
Proof.
 intros [O N] [A [X Y]]. cbn [position PlanProgram.removed PlanProgram.added] in A,X,Y.
 set (l:=a-p) in *. set (r:=n-l-x) in *.
 assert (P:p<=a) by (rewrite <-A;apply plus_left).
 assert (B:l+x<=n) by (rewrite X;apply plus_left).
 assert (Q:p+l<=length old).
 { rewrite X,!assoc in O. eapply trans;[|exact O]. rewrite <-assoc. apply plus_left. }
 assert (S:p+l<=length fresh).
 { rewrite Y,!assoc in N. eapply trans;[|exact N]. rewrite <-assoc. apply plus_left. }
 assert (L:a+x+r<=length old) by (rewrite <-A,<- !assoc;rewrite X,<- !assoc in O;exact O).
 assert (R:a+y+r<=length fresh) by (rewrite <-A,<- !assoc;rewrite Y,<- !assoc in N;exact N).
 unfold retained,quiet. cbn [position PlanProgram.removed PlanProgram.added].
 fold l. fold r.
 rewrite (less_false _ _ (proj1 (le_bool _ _) P)),(less_false _ _ (proj1 (le_bool _ _) B)).
 assert (E:Nat.eqb k (l+y+r)=true) by (rewrite Y;apply self_equal).
 rewrite E,(@collateral_equal old fresh p p l Q S),(@collateral_equal old fresh _ _ _ L R).
 now destruct (silent (changes (selected old p l) _)),(silent (changes (selected old (a+x) r) _)).
Qed.

(* Both meanings of retained are now connected: the comparison used
   by the proof model and the absence of collateral receipts actually
   produced by changedRuns. Even when they differ from the center,
   the observed wings are reapplied, never treated as part of it. *)
Theorem actual_envelope old fresh limit lo hi p before after n k a x y stop :
 nativeExtent (Some (length old)) (Some (length fresh)) (Some p) (Some before)
              (Some after)=Some (n,k) ->
 nativeRestrict limit lo hi (Some p) (Some n) (Some k)=Some (a,x,y,stop) ->
 outside old fresh p n k ->
 let l:=a-p in let r:=n-l-x in
 p+l=a /\ n=l+x+r /\ k=l+y+r /\
 QtCollateral.reconcile old fresh p l x y r=fresh /\
 retained (equalSlice (selected old) (selected fresh)) (receipt a x y) p n k None =
 quiet old fresh p n a x y.
Proof.
 intros Ext R O l r.
 pose proof (actual_bounds old fresh p before after Ext) as B.
 destruct lo as [u|], hi as [v|];try discriminate.
 pose proof (@restrict_shape limit u v p n k a x y stop R) as S.
 pose proof (@real_wings old fresh p n k a x y B S) as E.
 destruct S as [A [X Y]]. cbn [position PlanProgram.removed PlanProgram.added] in A,X,Y.
 fold l in A,X,Y. fold r in X,Y.
 split;[exact A|]. split;[exact X|]. split;[exact Y|]. split;[|exact E].
 apply any_envelope;now rewrite <-X,<-Y.
Qed.
Print Assumptions real_wings.
Print Assumptions actual_envelope.
