(* Binding starts at the former body rank. A group of more than one
   rule must have no hidden material between consecutive source rows. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rank Balance Damage Restriction StringEditor
 NativeEdit BreakProgram BreakOwnership RuleProgram RuleOwnerProgram RuleOwnership.
Require SourceBlocks SourceLex InlineProgram Native ScopeBoundaries.

Lemma lf_only s : onlyLF s=true <-> s=breaks (length s).
Proof.
 split.
 - induction s as [|c t IH];[reflexivity|].
   intro H. apply andb_iff in H as [A B]. apply eqb_true in A. subst c. cbn [length breaks].
   f_equal. now apply IH.
 - intro H. rewrite H. clear H. induction (length s);cbn [breaks onlyLF];auto.
Qed.
Inductive Grant (source:Text) (pairs:list (nat*Row)) :
 nat->nat->Text->option nat->list Row->Prop :=
 | Done p body prior:Grant source pairs p 0 body prior []
 | Take p n body prior r rs :
   ruleAt p pairs=Some r -> left r<right r -> right r<=length source ->
   (match prior with None=>True|Some z=>
      z<left r /\ onlyLF (selected source z (left r-z))=true end) ->
   Grant source pairs (S p) n body (Some (right r)) rs ->
   Grant source pairs p (S n) (LF::body) prior (r::rs).

Theorem gather_exact source pairs p n body prior rs :
 gather source pairs p n body prior=Some rs <-> Grant source pairs p n body prior rs.
Proof.
 split.
 - revert rs p body prior. induction n as [|n IH];intros rs p body prior E.
   + cbn [gather] in E. injection E as E. subst. constructor.
   + destruct body as [|c t];[discriminate|]. cbn [gather] in E.
     destruct (ruleAt _ _) as [r|] eqn:R;[|discriminate].
     destruct (andb _ _) eqn:B;[|discriminate].
     destruct (gather _ _ _ _ _ _) as [xs|] eqn:G;[|discriminate].
     injection E as E. subst rs. apply andb_iff in B as [C B]. apply eqb_true in C. subst c.
     apply andb_iff in B as [A P]. apply andb_iff in A as [L H].
     apply le_bool in L,H. apply Take;try assumption;[|now apply IH].
     destruct prior;[|exact I]. apply andb_iff in P as [K M]. apply le_bool in K. now split.
 - intro H. induction H as [|p n b prior r rs R L H B G IH];[reflexivity|].
   cbn [gather]. rewrite R. unfold next,inside,between,Nat.ltb.
   apply le_bool in L,H. rewrite L,H,IH. destruct prior;[|reflexivity].
   destruct B as [P Q]. apply le_bool in P. now rewrite P,Q.
Qed.

Lemma grant_size source pairs p n body prior rs :
 Grant source pairs p n body prior rs ->
 length rs=n /\ firstn n body=breaks n.
Proof. intro G. induction G;[now split|]. destruct IHG as [LL HH]. cbn. now rewrite LL,HH. Qed.

Theorem disjoint source pairs p n body prior rs :
 gather source pairs p n body prior=Some rs ->
 forall before a b after,rs=before++a::b::after ->
 right a<left b /\
 selected source (right a) (left b-right a)=
 breaks (length (selected source (right a) (left b-right a))).
Proof.
 intro G. apply gather_exact in G. induction G as [|p n t prev r rest R A B F G IH].
 - intros [|x xs] a b after E;discriminate.
 - intros [|x xs] a b after E;injection E as E W.
   + subst a rest. inversion G;subst.
     match goal with H:_ /\ onlyLF _=true|-_=>destruct H as [L M];split;[exact L|now apply lf_only] end.
   + eapply (IH xs);exact W.
Qed.

Lemma terminal_exact kind n : 0<n ->
 reopenCount kind (lineFeeds kind n)=n.
Proof.
 destruct n as [|n];[intro E;inversion E|].
 intros _. destruct kind;destruct n;reflexivity.
Qed.
Lemma extra_kept n : extra (2+n)=n.
Proof. unfold extra. now rewrite Operations.le_plus,sub_plus. Qed.
Theorem interior l r terminal :
 replacement true true terminal l r=LF::LF::breaks (extra l+extra r).
Proof.
 unfold replacement,joins. cbn [separation]. rewrite (comm _ 2). reflexivity.
Qed.
Theorem front l r terminal :
 replacement false true terminal l r=breaks (l+extra r).
Proof. unfold replacement,joins. cbn [separation]. now rewrite <-plus_n_O. Qed.
Theorem trailing kind left right prior n : 0<n ->
 let padding:=replacement prior false (lineFeeds kind n) left right in
 reopenCount kind (length padding)=n.
Proof.
 intro P. cbn zeta. unfold replacement,joins. rewrite break_length. now apply terminal_exact.
Qed.

(* The first LF closes the preceding row. The next row must be a gap
   even if new parsing would otherwise see a Setext or table separator. *)
Theorem interior_gap last l r terminal tail :
 oneLine last ->
 physical (last++replacement true true terminal l r++tail)=
 last::[]::physical (breaks (extra l+extra r)++tail).
Proof.
 intro L. rewrite interior. unfold physical at 1.
 change (EditRender.split (last++(LF::LF::breaks (extra l+extra r))++tail))
  with (EditRender.split (last++LF::LF::(breaks (extra l+extra r)++tail))).
 rewrite split_marker by exact L.
 change (physical (LF::(breaks (extra l+extra r)++tail))) with
    ([]::physical (breaks (extra l+extra r)++tail)). reflexivity.
Qed.
Theorem gap_not_header p q :
 SourceBlocks.payload q=[] ->
 SourceBlocks.headerShape p q=None /\ SourceBlocks.setext (SourceBlocks.payload q)=0.
Proof.
 intro P. unfold SourceBlocks.headerShape. rewrite P. now destruct (andb _ _).
Qed.

(* The new version must carry the same right-edge annotation through
   the history root. Earlier roots are immutable and cannot read it. *)
Theorem end_bound p a n value :
 let w:=note a n 0 value in
 endNote true 0 p p a n (Some w)=Some w /\
 (forall q m, endNote true 0 p p q m (Some w)=Some w -> q=a /\ m=n) /\
 (forall k z,endNote false k z p a n (Some w)=None).
Proof.
 unfold endNote. cbn [added consumed bodyAt]. rewrite !self_equal. split;[reflexivity|].
 split;[|reflexivity]. intros q m.
 destruct (Nat.eqb a q) eqn:A,(Nat.eqb n m) eqn:B;try discriminate.
 apply eqb_true in A,B. auto.
Qed.

Theorem written_exact (l r marker:Text) a b previous following terminal :
 let old:=breaks a++marker++breaks b in
 let new:=replacement previous following terminal a b in
 let s:=l++old++r in
 let plan:=Change l old new (Tail r) in
 legal s 0 plan ->
 submitAll s 0 plan (Some (0,[]))=Some (l++new++r) /\
 selected s (length l) (length old)=old /\
 splice (l++new++r) (length l) (length new) old=s /\
 splice s (length l) (length old) new=l++new++r.
Proof.
 intros old new s plan H. split;[exact (native_all_edits plan H)|].
 split;[apply copy_exact|]. split;apply write_exact.
Qed.
Print Assumptions gather_exact.
Print Assumptions disjoint.
Print Assumptions interior_gap.
Print Assumptions trailing.
Print Assumptions written_exact.
