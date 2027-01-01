(* The metric of four spaces is measured once in the regular face.
   The algebra is exact in subpixel units. DPI and the result of floor
   are device observations, not axioms about floating-point arithmetic. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Restriction Damage ScopeBoundaries LayoutPolicyProgram.
Require Bridge PageSplice ImageNumber PasteProgram FenceProgram ReceiptSelection.

Lemma zero n:n*0=0.
Proof. induction n;auto. Qed.
Lemma times a b:a*b=b*a.
Proof.
 induction a;[symmetry;apply zero|]. rewrite ImageNumber.times_step.
 cbn [Nat.mul]. rewrite IHa. apply comm.
Qed.
Lemma order a b k:a<=b ->a*k<=b*k.
Proof. intro L. rewrite (times a k),(times b k). now apply ImageNumber.times_order. Qed.
Lemma joined a b c:a*(b*c)=a*b*c.
Proof.
 assert (T:forall x y z,(x+y)*z=x*z+y*z).
 { induction x;intros;[reflexivity|]. cbn [Nat.mul Nat.add]. now rewrite IHx,assoc. }
 induction a;[reflexivity|]. cbn [Nat.mul]. now rewrite T,IHa.
Qed.
Theorem four_spaces measure :
 length (indentation columns)=4 /\
 fst (pitch measure)=snd (pitch measure)*measure (indentation columns).
Proof. split;reflexivity. Qed.
Theorem density measure screen base :
 let actual:=nominal measure screen base in
 fst actual*screen=snd actual*base*width measure.
Proof.
 unfold nominal,pitch,cell. cbn [fst snd]. rewrite <-!joined. f_equal.
 now rewrite (times base screen),(times (width measure) (screen*base)),<-joined.
Qed.
Theorem next_column origin x stride k :
 origin+k*stride<=x ->x<origin+S k*stride ->
 x<stop origin stride k /\ stop origin stride k=origin+S k*stride /\
 (forall n,x<origin+n*stride ->S k<=n).
Proof.
 intros A B. split;[exact B|]. split;[reflexivity|].
 intros n C. destruct (Bridge.le_choice (S k) n) as [L|R];[exact L|].
 destruct (Nat.leb n k) eqn:N.
 - apply le_bool in N. pose proof (plus_both (le_n origin) (order n k stride N)) as P.
   exact (False_rect _ (Bridge.no_cycle (trans C (trans P A)))).
 - exact (PageSplice.opposite _ _ N).
Qed.

(* The file command chooses a language-neutral carrier. It never
   guesses a fence from the extension of a program file. *)
Theorem explicit_iff xs :
 explicit xs=true <->
 exists l s t marker,xs=l++s::t /\ FenceProgram.readFence s=Some marker.
Proof.
 induction xs as [|h xs IH].
 - split;[discriminate|intros [[|x t] [s [r [m [H _]]]]];discriminate].
 - cbn [explicit]. destruct (FenceProgram.readFence h) as [m|] eqn:E.
   + split;[intro;exists [],h,xs,m;auto|reflexivity].
   + rewrite IH. split.
     * intros [l [s [t [v [A B]]]]]. exists (h::l),s,t,v. now rewrite A.
     * intros [[|x l] [s [t [v [A B]]]]].
       -- injection A as -> _. congruence.
       -- injection A as _ A. exists l,s,t,v. auto.
Qed.
Theorem literal_dominates raw setting html md content :
 raw=true \/ setting=true ->route raw setting html md content=PasteProgram.FileLiteral.
Proof. unfold route,PasteProgram.fileMode. destruct raw,setting;intuition discriminate. Qed.
Theorem file_controls html md content :
 route false false html md content=
 if html then PasteProgram.FileWeb
 else if orb md (explicit (physical content)) then PasteProgram.FileMarkup else PasteProgram.FileText.
Proof. reflexivity. Qed.
Print Assumptions four_spaces.
Print Assumptions density.
Print Assumptions next_column.
Print Assumptions explicit_iff.
