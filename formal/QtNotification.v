(* Successful native damage is a statement about the outside of TWO
   windows. There is no hypothesis that either discarded wing is clean.
   Reconstruct both documents from their observed coordinates. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender NativeEdit Native Operations Rank Balance
 StringEditor Restriction Selection GridCommand SparseReplay
 Notice Kernel PlanProgram DeliveryProgram NotificationFrame QtCollateral.
Set Implicit Arguments.

Lemma factor (s:Text) p l n r : p+(l+n+r)<=length s ->
 exists pre a x b tail, s=pre++a++x++b++tail /\
 length pre=p /\ length a=l /\ length x=n /\ length b=r.
Proof.
 intro H.
 replace (p+(l+n+r)) with (p+l+(n+r)) in H by (now rewrite !assoc).
 assert (W:p+l<=length s) by (eapply trans;[apply plus_left|exact H]).
 destruct (cut_at s p l W) as [pre [a [rest [D [P L]]]]].
 rewrite D,!length_app,P,L,(assoc p l (length rest)) in H.
 apply strip_base in H.
 destruct (cut_at rest n r H) as [x [b [tail [F [N R]]]]].
 exists pre,a,x,b,tail. rewrite D,F. auto.
Qed.
Lemma prefix_of pre a x b tail p : length pre=p ->
 firstn p (pre++a++x++b++tail:Text)=pre.
Proof. intro P. subst. apply keep_prefix. Qed.
Lemma suffix_of pre a x b tail p n : length pre=p -> length a+length x+length b=n ->
 skipn (p+n) (pre++a++x++b++tail:Text)=tail.
Proof.
 intros <- <-. rewrite !assoc,<-!length_app.
 rewrite (app_assoc pre a),(app_assoc (pre++a) x),(app_assoc ((pre++a)++x) b). apply drop_prefix.
Qed.

Theorem any_envelope old fresh p l n k r :
 within old fresh p (l+n+r) (l+k+r) ->
 outside old fresh p (l+n+r) (l+k+r) ->
 reconcile old fresh p l n k r=fresh.
Proof.
 intros [B D] [L R].
 destruct (factor old p l n r B) as [pre [a [x [b [tail [O [P [A [X C]]]]]]]]].
 destruct (factor fresh p l k r D) as [q [u [y [v [post [F [Q [U [Y V]]]]]]]]].
 rewrite O,F in L,R|-*.
 rewrite (prefix_of pre a x b tail P),(prefix_of q u y v post Q) in L.
 assert (W:length a+length x+length b=l+n+r) by now rewrite A,X,C.
 assert (Z:length u+length y+length v=l+k+r) by now rewrite U,Y,V.
 rewrite (suffix_of pre a x b tail P W),(suffix_of q u y v post Q Z) in R.
 subst q post. rewrite <-P,<-A,<-X,<-Y,<-C. apply all_three;congruence.
Qed.

Definition applyCut (old fresh:Text) p take put c :=
 let l:=position c-p in let r:=take-l-removed c in
 if retained (fun _ _ _=>true) c p take put None
 then Some (reconcile old fresh p l (removed c) (added c) r)
 else None.
Lemma cut_exact old fresh p take put c value :
 within old fresh p take put -> outside old fresh p take put ->
 applyCut old fresh p take put c=Some value -> value=fresh.
Proof.
 intros B O. unfold applyCut,retained. cbv zeta.
 destruct (orb _ _) eqn:E;[discriminate|]. intro H. injection H as H. subst value.
 apply discard in E as [E _]. apply discard in E as [E _].
 apply discard in E as [E K]. apply discard in E as [_ N].
 apply kept,eqb_true in K. apply less_true,le_bool in N.
 pose proof (@widths _ _ _ N) as W.
 apply any_envelope;rewrite <-W,<-K;assumption.
Qed.
Definition linear limit grant old fresh pos take put :=
 match grant with
 | Some (lo,hi)=>
   match nativeRestrict limit (Some lo) (Some hi) (Some pos) (Some take) (Some put) with
   | Some (at_,n,k,_)=>if spliceable (length old) at_ n k limit
       then applyCut old fresh pos take put (receipt at_ n k) else None
   | None=>if Nat.eqb take put
      then Some (observe old fresh old pos pos take)
      else if spliceable (length old) pos take put limit
        then Some (splice old pos take (selected fresh pos put)) else None
   end
 | None=>if spliceable (length old) pos take put limit
         then Some (splice old pos take (selected fresh pos put)) else None end.
Theorem separate_equal old fresh p n :
 within old fresh p n n -> outside old fresh p n n ->
 observe old fresh old p p n=fresh.
Proof.
 intros [O F] [L R].
 destruct (cut_at old p n O) as [a [x [b [E [P X]]]]].
 destruct (cut_at fresh p n F) as [d [y [e [D [Q Y]]]]].
 subst old fresh.
 assert (A:a=d).
 { replace p with (length a) in L by assumption. rewrite keep_prefix in L.
   replace (length a) with (length d) in L by congruence. now rewrite keep_prefix in L. }
 subst d. assert (C:b=e).
 { replace p with (length a) in R by assumption. replace n with (length x) in R by assumption.
   rewrite <-length_app,(app_assoc a x),drop_prefix in R.
   replace (length (a++x)) with (length (a++y)) in R by (rewrite !length_app;congruence).
   now rewrite (app_assoc a y),drop_prefix in R. }
 subst e. unfold observe. rewrite <-P,<-X,copy_exact.
 assert (K:length x=length y) by congruence.
 rewrite K,copy_exact. now apply apply_exact.
Qed.
Theorem successful_linear limit grant old fresh pos take put value :
 within old fresh pos take put -> outside old fresh pos take put ->
 linear limit grant old fresh pos take put=Some value -> value=fresh.
Proof.
 intros B O. unfold linear. destruct grant as [[lo hi]|].
 - destruct (nativeRestrict _ _ _ _ _ _) as [[[[a n] k] stop]|] eqn:G.
   + destruct (spliceable _ _ _ _ _);[eapply cut_exact;eassumption|discriminate].
   + destruct (Nat.eqb take put) eqn:E.
     * apply eqb_true in E. subst put. intro H. injection H as <-. apply separate_equal;assumption.
     * destruct (spliceable _ _ _ _ _);[|discriminate]. intro H. injection H as <-. apply exact_write,O.
 - destruct (spliceable _ _ _ _ _);[|discriminate]. intro H. injection H as <-. apply exact_write,O.
Qed.
Print Assumptions any_envelope.
Print Assumptions successful_linear.
