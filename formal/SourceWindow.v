(* Find the change from the two computed syntax streams. Even a change
   outside the character splice (for instance a forward reference) can
   change the dependency graph. There is no caller-supplied edit window. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender ScopeNative Scopes ScopeBoundaries StableRejoin.

Definition unitEq (a b:Unit) : {a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Definition streamEq (a b:list Unit) : {a=b}+{a<>b}.
Proof. decide equality. apply unitEq. Defined.

Record Split := splitAt { shared:list Unit; removed:list Unit; added:list Unit }.
Fixpoint common (a b:list Unit) :=
 match a,b with
 | x::xs,y::ys=>
   if unitEq x y then
     let rest:=common xs ys in splitAt (x::shared rest) (removed rest) (added rest)
   else splitAt [] a b
 | _,_=>splitAt [] a b
 end.
Theorem exact_split a : forall b,
 let s:=common a b in a=shared s++removed s /\ b=shared s++added s.
Proof.
 induction a as [|x xs IH];intros [|y ys];try (now split).
 cbn [common]. destruct (unitEq x y) as [->|N];[|now split].
 destruct (IH ys) as [A B]. cbn [app shared removed added]. now split;f_equal.
Qed.
Fixpoint reverseOnto (xs acc:list Unit) :=
 match xs with []=>acc | h::t=>reverseOnto t (h::acc) end.
Definition reverse xs := reverseOnto xs [].
Lemma reverse_over xs : forall mid tail,
 reverseOnto (reverseOnto xs mid) tail=reverseOnto mid (xs++tail).
Proof. induction xs;intros;[reflexivity|]. cbn [reverseOnto]. rewrite IHxs. reflexivity. Qed.
Lemma reversed xs : reverse (reverse xs)=xs.
Proof. unfold reverse. rewrite reverse_over. apply append_nil. Qed.
Lemma reverse_append xs : forall acc,
 reverseOnto xs acc=reverse xs++acc.
Proof.
 induction xs; intro acc;[reflexivity|]. unfold reverse at 1.
 cbn [reverseOnto]. rewrite IHxs, (IHxs [a]),<-app_assoc. reflexivity.
Qed.
Lemma rev_concat xs : forall ys, reverse (xs++ys)=reverse ys++reverse xs.
Proof.
 induction xs as [|h t IH];intro ys;[change (reverse ys=reverse ys++[]);now rewrite append_nil|].
 change (reverseOnto (t++ys) [h]=reverse ys++reverseOnto t [h]).
 rewrite !reverse_append,IH,app_assoc. reflexivity.
Qed.
Definition back a b :=
 let s:=common (reverse a) (reverse b) in
 splitAt (reverse (shared s)) (reverse (removed s)) (reverse (added s)).
Lemma back_exact a b :
 let s:=back a b in a=removed s++shared s /\ b=added s++shared s.
Proof.
 destruct (exact_split (reverse a) (reverse b)) as [A B].
 apply (f_equal reverse) in A,B. rewrite reversed,rev_concat in A,B.
 exact (conj A B).
Qed.

Record Change := delta { front:list Unit; erase:list Unit; put:list Unit; suffix:list Unit }.
Definition difference a b :=
 let s:=common a b in let p:=shared s in
 let t:=back (removed s) (added s) in
 let from:=length p+length (removed t) in
 let dest:=length p+length (added t) in
 (* The same source units can have different absolute reach. Keep the
    suffix only if translating its evidence reproduces the new input. *)
 if streamEq (moveRows from dest (shared t)) (shared t)
 then delta p (removed t) (added t) (shared t)
 else delta p (removed s) (added s) [].
Definition prior d := front d++erase d++suffix d.
Definition updated d := front d++put d++
 moveRows (length (front d)+length (erase d)) (length (front d)+length (put d)) (suffix d).
Theorem difference_exact a b :
 prior (difference a b)=a /\ updated (difference a b)=b.
Proof.
 destruct (exact_split a b) as [A B].
 unfold difference. set (s:=common a b) in *.
 destruct (back_exact (removed s) (added s)) as [C D].
 set (t:=back (removed s) (added s)) in *.
 destruct (streamEq _ _) as [E|N];unfold prior,updated;cbn [front erase put suffix].
 - rewrite E,<-C,<-D. now split.
 - change (shared s++removed s++[]=a /\ shared s++added s++[]=b).
   rewrite !append_nil. now split.
Qed.

(* Keep the stored prefix and suffix. Never evaluate the old parser
   again on the implementation side. Only the wings and middle are swept. *)
Definition replaceInside (cached:list (Unit*bool)) d :=
 let '(head,l):=beforeRegion (front d) in
 let r:=fst (afterRegion (suffix d)) in
 let from:=length (front d)+length (erase d) in
 let dest:=length (front d)+length (put d) in
 firstn (length head) cached ++
 ScopeBoundaries.run (length head) (l++put d++moveRows from dest r) ++
 moveOutput from dest (skipn (length head+length (l++erase d++r)) cached).
Definition renew cached next :=
 let old:=owners cached in
 if streamEq old next then cached else replaceInside cached (difference old next).
Lemma window_exact d :
 replaceInside (parseUnits (prior d)) d=parseUnits (updated d).
Proof. destruct d;apply rejoin_all. Qed.
Theorem renew_exact a b : renew (parseUnits a) b = parseUnits b.
Proof.
 unfold renew. rewrite all_units. destruct (streamEq a b) as [->|N];[reflexivity|].
 pose proof (window_exact (difference a b)) as H.
 destruct (difference_exact a b) as [A B]. now rewrite A,B in H.
Qed.
Theorem renew_matches_independent a b :
 renew (parseUnits a) b=paintFirst false [] (blocks 0 0 b).
Proof. rewrite renew_exact. apply joined_damage. Qed.
Print Assumptions difference_exact.
Print Assumptions renew_matches_independent.

Require Import RecoveryProgram Recovery.
Definition release grid_ (prior:bool) bad :=
 let verdict:=if prior then
        revisit (deliveredEvent grid_ true) bad false 1 2 1 true bad 1
      else install (deliveredEvent grid_ true) false bad 1 in
 showsRepair prior bad verdict.
Lemma settled_decision g was now : release g was now=now.
Proof. destruct g,was,now;reflexivity. Qed.
Fixpoint recover (old:list bool) (xs:list (Unit*bool)) :=
 match xs with
 | []=>[]
 | (u,d)::rest=>
    let '(prior,tail):=match old with []=>(false,[]) | h::t=>(h,t) end in
    (u,release (grid u) prior d)::recover tail rest
 end.
Theorem recover_any xs : forall old, recover old xs=xs.
Proof.
 induction xs as [|[u d] rest IH]; intros [|a b];try reflexivity;
 cbn [recover];now rewrite settled_decision,IH.
Qed.
