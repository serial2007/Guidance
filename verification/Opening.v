(* Generic reductions for positional residuals. They see the formula
   list emitted by sourceProof, never a table of expected obligation IDs. *)
Require Export Decision.
Section Orders.
Context {D:Type}.
Lemma after_append p a b (r:Cursor D):
 advance p (a++b) r=
 match advance p a r with Some s=>advance p b s|None=>None end.
Proof.
 revert r. induction a as [|i t IH];intro r;[reflexivity|].
 cbn [app advance]. destruct (segment p i r);[apply IH|reflexivity].
Qed.
Lemma reached_one p at_ tail (c r:Cursor D):
 present (segment p at_ c)=true->
 advance p tail (nextCursor p at_ c)=Some r->
 advance p (at_::tail) c=Some r.
Proof.
 cbn [advance]. unfold nextCursor. destruct (segment p at_ c);[auto|discriminate].
Qed.
End Orders.

Definition handoffToConsumer p plan :=
 prefix plan=issued plan++decodedPC plan::[] /\
 exists i a b,comparator p plan=Some i /\
   args i=a::b::arg 0%uint63 64%uint63 (decodedReg plan) 0%uint63::[].
Lemma actualRight p plan (site:handoffToConsumer p plan) {D} (r:Cursor D) left right:
 readBinding p plan r=Some (left,right)->
 observeAt (decodedReg plan) (Some r)=Some right.
Proof.
 destruct site as [_ [i [a [b [F X]]]]].
 unfold readBinding,observeAt. cbv zeta. rewrite F.
 destruct (onSite plan _);[|discriminate]. destruct (rest r) as [|ev t];[discriminate|].
 rewrite X. cbv zeta. destruct (scalar _ _ b) as [l|];[|discriminate].
 unfold scalar,operand. cbn [kind bits lo I.eqb].
 destruct (lookup _ _) as [v|];[|discriminate].
 destruct (defined v);[|discriminate].
 destruct (atPointer l _),(atPointer _ _);intro K;congruence.
Qed.
Theorem identicalRead p plan (site:handoffToConsumer p plan) {D:Type} dec d (a:Run D) c:
 advance p (prefix plan) (start a)=Some c->
 present (readBinding p plan c)=true->
 matchInput p plan D dec d a=true->
 Some (snd (otherwise (d,d) (readBinding p plan c)))=output p plan D dec d a.
Proof.
 intros Path Pair Input. destruct (readBinding p plan c) as [[l r]|] eqn:E;[|discriminate].
 unfold output,encode. rewrite Input. rewrite (proj1 site),after_append in Path.
 destruct (advance p (issued plan) (start a)) as [w|];[|discriminate].
 cbn [decode advance] in *. destruct (segment p (decodedPC plan) w) as [u|];[|discriminate].
 injection Path as ->. exact (eq_sym (actualRight _ _ site _ _ _ E)).
Qed.

(* A reduction removes only leaves with proof terms. Keep both directions
   of membership so pruning cannot alter the fact being checked. *)
Record Review (fs:list Formula):=review {
 openLeaves:list Formula; established:list Formula;
 coversAll:forall f,member f fs <-> member f openLeaves \/ member f established;
 verified:satisfies established
}.
Arguments review {fs}.
Arguments openLeaves {fs}.
Arguments established {fs}.
Arguments verified {fs}.
Arguments coversAll {fs}.
Definition finished:Review [].
Proof. refine (review [] [] _ _);[cbn;tauto|intros k P H;contradiction]. Defined.
Definition postpone {fs} f (r:Review fs):Review (f::fs).
Proof.
 refine (review (f::openLeaves r) (established r) _ (verified r)).
 intro x. cbn [member]. pose proof (coversAll r x). tauto.
Defined.
Definition establish {fs} k (P:Prop) (v:P) (r:Review fs):Review ((k,P)::fs).
Proof.
 refine (review (openLeaves r) ((k,P)::established r) _ _).
 - intro f. cbn [member]. pose proof (coversAll r f). tauto.
 - intros i Q [E|M];[now injection E as -> ->|exact (verified r i Q M)].
Defined.
Theorem faithful_review fs (r:Review fs):
 satisfies (openLeaves r)<->satisfies fs.
Proof.
 split;intros H k P M.
 - apply (coversAll r) in M as [M|M];[exact (H k P M)|exact (verified r k P M)].
 - apply (H k). apply (coversAll r). now left.
Qed.
Definition reported fs (r:Review fs) k:=
 forall P,member (k,P) (openLeaves r)->P.
Lemma complete_remaining fs (r:Review fs) k:
 reported fs r k ->forall P,member (k,P) fs->P.
Proof.
 intros H Q M. apply (coversAll r) in M as [O|V].
 - exact (H _ O).
 - exact (verified r _ _ V).
Qed.
Definition reviewedCheck fs (r:Review fs) (Q:Checked fs):Checked (openLeaves r).
Proof.
 destruct Q as [H|k N].
 - apply cleared. intros i A M. apply (H i). apply (coversAll r). now left.
 - apply (located k). destruct N as [A [M F]].
   destruct (proj1 (coversAll r _) M) as [L|L].
   + exists A;auto.
   + exfalso. exact (F (verified r _ _ L)).
Defined.
Fixpoint memberDec k (xs:list nat):{member k xs}+{~member k xs}.
Proof.
 destruct xs as [|x xs];[right;now intro|].
 cbn [member]. destruct (nat_dec k x), (memberDec k xs);intuition.
Defined.

(* A logical consequence is different from an unconditionally valid
   leaf. A negative witness is routed to an actual failing predecessor.
   Keeping that predecessor is mandatory in both directions. *)
Record Dependencies (fs:list Formula):=dependencies {
 independentLeaves:list Formula;
 impliedLeaves:list (nat*nat);
 retained:forall x,member x independentLeaves->member x fs;
 impliesAll:satisfies independentLeaves -> satisfies fs;
 reassign:forall i,failed fs i -> exists j,failed independentLeaves j
}.
Arguments dependencies {fs}.
Arguments independentLeaves {fs}.
Arguments impliedLeaves {fs}.
Arguments retained {fs}.
Arguments impliesAll {fs}.
Arguments reassign {fs}.
Definition completeList:Dependencies [].
Proof.
 refine (dependencies [] [] (fun _ h=>h) (fun h=>h) _).
 intros i F;now exists i.
Defined.
Definition leave {fs} f (t:Dependencies fs):Dependencies (f::fs).
Proof.
 refine (dependencies (f::independentLeaves t) (impliedLeaves t) _ _ _).
 - intros x [E|M];[now left|right;exact (retained t _ M)].
 - intros H k Q [E|M];[apply (H k);now left|].
   refine (impliesAll t _ k Q M). intros j R L. apply (H j). now right.
 - intros k [Q [[E|M] N]].
   + exists k,Q. split;[now left|exact N].
   + destruct (reassign t k (ex_intro _ _ (conj M N))) as [j [R [L B]]].
     exists j,R. split;[now right|exact B].
Defined.
Definition via {fs} i j (A B:Prop) (reason:A->B) (t:Dependencies fs):
 Dependencies ((i,A)::(j,B)::fs).
Proof.
 refine (dependencies ((i,A)::independentLeaves t) ((j,i)::impliedLeaves t) _ _ _).
 - intros x [E|M];[now left|right;right;exact (retained t _ M)].
 - intros H k Q [E|[E|M]].
   + apply (H k). now left.
   + injection E as -> ->. apply reason. apply (H i). now left.
   + refine (impliesAll t _ k Q M). intros n R L. apply (H n). now right.
 - intros k [Q [[E|[E|M]] N]].
   + exists k,Q. split;[now left|exact N].
   + injection E as -> ->. exists i,A. split;[now left|auto].
   + destruct (reassign t k (ex_intro _ _ (conj M N))) as [n [R [L B_]]].
     exists n,R. split;[now right|exact B_].
Defined.
Theorem dependency_iff fs (c:Dependencies fs):
 satisfies (independentLeaves c)<->satisfies fs.
Proof.
 split;[apply impliesAll|]. intros H k P M. apply (H k). now apply (retained c).
Qed.
