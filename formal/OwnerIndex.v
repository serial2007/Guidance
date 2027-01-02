(* The certificate of a source range is a unique pair of physical cuts,
   never a text search, a row count or an assumed successful lookup. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Rank Balance Damage ReceiptSelection SeparatorProgram.
Require ColumnKernel.
Definition raw s:=(rawLeft s,rawRight s).
Definition active n size x z xs s:=member s xs /\ matches n size x z s=true.
Definition ambiguous n size x z xs:=
 exists u v,active n size x z xs u /\ active n size x z xs v /\ raw u<>raw v.
Definition unique n size x z xs a b:=
 (exists s,active n size x z xs s /\ raw s=(a,b)) /\
 forall s,active n size x z xs s->raw s=(a,b).
Definition absent n size x z xs:=forall s,~active n size x z xs s.
Lemma cons_active n size x z h t s:
 active n size x z (h::t) s <->
 (s=h /\ matches n size x z h=true) \/ active n size x z t s.
Proof. unfold active. cbn [member]. intuition congruence. Qed.
Lemma collision n size x z h t:
 ambiguous n size x z t ->ambiguous n size x z (h::t).
Proof.
 intros [u [v [U [V D]]]]. exists u,v.
 split;[apply cons_active;now right|]. split;[apply cons_active;now right|exact D].
Qed.
Theorem classify n size x z xs:
 match lookup n size x z xs with
 | Missing=>absent n size x z xs
 | Conflict=>ambiguous n size x z xs
 | Bound a b=>unique n size x z xs a b end.
Proof.
 induction xs as [|h t IH].
 - intros s [[] _].
 - cbn [lookup]. destruct (lookup n size x z t) as [| |a b] eqn:L.
   + destruct (matches n size x z h) eqn:H.
     * split.
       -- exists h. split;[split;[now left|exact H]|reflexivity].
       -- intros s A. apply cons_active in A as [[-> _]|T];[reflexivity|].
          now destruct (IH s T).
     * intros s A. apply cons_active in A as [[_ T]|T];[congruence|exact (IH s T)].
   + destruct (matches n size x z h);now apply collision.
   + destruct IH as [[v [V R]] U]. destruct (matches n size x z h) eqn:H.
     * cbn [add]. destruct (andb _ _) eqn:E.
       -- apply andb_iff in E as [A B]. apply eqb_true in A,B. split.
          ++ exists v. split;[apply cons_active;now right|exact R].
          ++ intros s S. apply cons_active in S as [[-> _]|T];[unfold raw;now rewrite A,B|auto].
       -- exists h,v. split;[split;[now left|exact H]|].
          split;[apply cons_active;now right|]. rewrite R. unfold raw.
          intro C. injection C as A B. rewrite A,B,!NativeEdit.self_equal in E. discriminate.
     * split.
       -- exists v. split;[apply cons_active;now right|exact R].
       -- intros s S. apply cons_active in S as [[_ X]|T];[congruence|auto].
Qed.
Lemma exact n size x z xs a b:unique n size x z xs a b->
 member (span x z a b) xs /\ x<=z /\ z<=n /\ a<b /\ b<=size.
Proof.
 intros [[[i j l r] [[H M] E]] _]. unfold matches,ColumnKernel.owner in M.
 cbn [bodyLeft bodyRight rawLeft rawRight] in M.
 repeat rewrite andb_iff in M. destruct M as [[[[X Z] A] B] [I J]].
 apply eqb_true in I,J. unfold raw in E. cbn [rawLeft rawRight] in E.
 injection E as -> ->. subst i j. repeat split;try assumption;now apply le_bool.
Qed.
