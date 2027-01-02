(* The property sequence is extracted from the C++ range expression.
   Repeated writes to one name shadow older entries. A missing QVariant
   clears a value instead of inheriting the target's previous setting. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender OwnerPath OwnerReplay ViewProgram.
Fixpoint listedKey k (xs:list Text):Prop:=match xs with
 | []=>False | h::t=>h=k \/ listedKey k t end.
Definition saved doc:=values (write keys doc []).
Lemma unchanged k src ks:forall dst,read k dst=read k src->
 read k (write ks src dst)=read k src.
Proof.
 induction ks as [|h t IH];intros dst E;[exact E|].
 cbn [write]. apply IH. cbn [read]. destruct (equal k h) eqn:A;[|exact E].
 apply equal_iff in A. now subst.
Qed.
Lemma restored ks src:forall k dst,listedKey k ks->
 read k (write ks src dst)=read k src.
Proof.
 induction ks as [|h t IH];intros k dst M;[contradiction|].
 cbn [write]. destruct M as [->|M];[apply unchanged|now apply IH].
 cbn [read]. rewrite (proj2 (equal_iff k k) eq_refl). reflexivity.
Qed.
Lemma listed xs ys:forall ks,
 (forall k,listedKey k ks->read k xs=read k ys)->
 map (fun k=>read k xs) ks=map (fun k=>read k ys) ks.
Proof.
 induction ks as [|h t IH];intros H;[reflexivity|].
 cbn [map]. rewrite (H h (or_introl eq_refl)),IH;[reflexivity|].
 intros k M. apply H. now right.
Qed.
Theorem frozen src:saved src=values src.
Proof.
 unfold saved,values. apply listed. intros k M. now apply restored.
Qed.
Lemma all_reads xs ys ks:
 compare ks xs ys=true <->
 map (fun k=>read k xs) ks=map (fun k=>read k ys) ks.
Proof.
 induction ks as [|h t IH];[split;reflexivity|].
 cbn [compare map]. destruct (equality (read h xs) (read h ys)) as [E|N].
 - rewrite E. split;[intros X;now rewrite (proj1 IH X)|intros X;apply IH;now injection X].
 - split;[discriminate|intro H;now injection H].
Qed.
Theorem matches xs ys:compare keys xs ys=true <-> saved xs=values ys.
Proof. rewrite frozen. exact (all_reads _ _ _). Qed.
