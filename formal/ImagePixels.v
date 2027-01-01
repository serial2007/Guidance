(* Positive finite binary image observations are exact rationals. The
   denominator can be any positive integer, covering all powers of two,
   including subnormal inputs. 0.5 and every compared n+0.5 below 8192
   are exactly representable. Never form a native integer before clipping. *)
From Corelib Require Import Lists.ListDef Init.Nat Setoids.Setoid.
Require SparseReplay.
Require Import EditRender Operations Rendering NativeEdit StringEditor Rank Balance
 Bridge Restriction Selection ParserBytes ImageLabelProgram ImageLabel ImageNumber
 RotationProgram ImageRecord.
Set Implicit Arguments.
Local Set Warnings "-abstract-large-number".
Definition classify n scale :=
 let denominator:=S scale in
 if Nat.eqb n 0 then Invalid else
 Positive (n/denominator) (Nat.leb denominator ((n mod denominator)+(n mod denominator))).
Lemma rational_parts n scale :
 let q:=n/(S scale) in let r:=n mod S scale in
 q*S scale+r=n /\ r<S scale.
Proof. destruct (parts n scale) as [A B]. split;[exact B|apply le_n_S,A]. Qed.
Lemma half_threshold n scale:
 let q:=n/(S scale) in let r:=n mod S scale in
 (Nat.leb (S scale) (r+r)=true <-> q*S scale+q*S scale+S scale<=n+n).
Proof.
 intros q r. destruct (rational_parts n scale) as [A _]. fold q r in A.
 assert (E:n+n=q*S scale+q*S scale+(r+r)).
 { rewrite <-A. rewrite !assoc. rewrite <- (assoc (q*S scale) r (q*S scale)).
   rewrite (comm r (q*S scale)). now rewrite assoc. }
 rewrite E,<-le_bool. split;[apply plus_both,le_n|apply SparseReplay.strip_base].
Qed.
Theorem physical n scale : 0<n ->
 let q:=n/S scale in
 let high:=Nat.leb (q*S scale+q*S scale+S scale) (n+n) in
 pixels (classify n scale)=bounded (if high then q+1 else q).
Proof.
 intros P q high. unfold classify.
 assert (Z:Nat.eqb n 0=false) by (destruct n;[inversion P|reflexivity]).
 rewrite Z. fold q. set (r:=n mod S scale).
 assert (T:Nat.leb (S scale) (r+r)=high).
 { unfold high. destruct (Nat.leb (S scale) (r+r)) eqn:A.
   - symmetry. apply le_bool. exact (proj1 (half_threshold n scale) A).
   - destruct (Nat.leb _ (n+n)) eqn:B;[|reflexivity].
     apply le_bool in B. pose proof (proj2 (half_threshold n scale) B) as H.
     fold r in H. congruence. }
 rewrite T. destruct (Nat.ltb q 8192) eqn:B.
 - apply observed_bin. apply le_bool,B.
 - apply less_true in B. cbn [pixels]. rewrite B. apply le_bool in B.
   assert (K:forall x,8192<=x -> bounded x=8192).
   { intros x L. unfold bounded. destruct (Nat.eqb x 0) eqn:E.
     - apply eqb_true in E. subst. inversion L.
     - destruct (Nat.ltb _ _) eqn:R;[reflexivity|].
       apply less_true,le_bool in R. exact (Balance.both_way R L). }
   symmetry. apply K. destruct high;[exact (trans B (plus_left _ _))|exact B].
Qed.
Print Assumptions physical.
