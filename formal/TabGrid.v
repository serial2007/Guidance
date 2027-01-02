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

Theorem four_spaces measure :
 length (indentation columns)=4 /\
 fst (pitch measure)=snd (pitch measure)*measure (indentation columns).
Proof. split;reflexivity. Qed.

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
