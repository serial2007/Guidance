(* No application lemmas. The generator specializes this calculus with
   the two compiler graphs named by the user equation. *)
From Corelib Require Import Lists.ListDef Numbers.BinNums.
Require Import SSA.
Notation "[ a ]" := (cons a nil).

Definition member {A:Type} (x:A) := fix go (xs:list A) : Prop :=
 match xs with []=>False | h::t=>x=h \/ go t end.
Lemma left_part {A} (x:A) l r :member x l ->member x (l++r).
Proof. induction l;cbn;tauto. Qed.
Lemma right_part {A} (x:A) l r :member x r ->member x (l++r).
Proof. induction l;cbn;tauto. Qed.
Lemma mapped {A B} (f:A->B) x xs:member x xs ->member (f x) (map f xs).
Proof. induction xs;[contradiction|]. intros [->|H];[left;reflexivity|right;now apply IHxs]. Qed.

(* The pair (block,offset) addresses the exact SSA instruction in the
   frozen IR. A cut is an attribution point, never a feasibility guard.
   No alias assumption or caller-selected loop bound removes an edge. *)
Record Block := node {
 pc:N; operations:list Op; outputContact:option nat; returns:bool; next:list N
}.
Definition Program := list Block.
Definition exitSite b:Site:=(pc b,Nat.pred (length (operations b))).
Definition contact b:=option_map (fun index=>(pc b,index)) (outputContact b).
(* The backwards pass marks PCs that can reach a normal return
   without another contact. Its output is untrusted. Check a postfixed
   invariant against every successor (also loops and exceptional edges).
   If even one edge is missed the native certificate cannot compile. *)
Record Boundary:=boundary { needed:N->bool; cuts:list Site }.
Definition sameSite (a b:Site):{a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Fixpoint listed site xs:=match xs with
 | []=>false | x::t=>if sameSite x site then true else listed site t end.
Lemma found site xs:listed site xs=true ->member site xs.
Proof.
 induction xs as [|x t IH];[discriminate|]. cbn [listed].
 destruct (sameSite x site) as [->|_];[intro;now left|intro H;right;auto].
Qed.
Fixpoint anyNeeded cover xs:=match xs with
 | []=>false|x::t=>orb (needed cover x) (anyNeeded cover t) end.
Definition bound b cover:=
 if orb (returns b) (anyNeeded cover (next b))
 then match contact b with Some s=>listed s (cuts cover)|None=>needed cover (pc b) end
 else true.
Fixpoint closedEdges p cover:=match p with
 | []=>true|b::t=>andb (bound b cover) (closedEdges t cover) end.
Definition entry:Site:=(N0,0).
Definition checked p cover:=andb (closedEdges p cover)
 (if needed cover N0 then listed entry (cuts cover) else true).
Lemma yesBoth a b:andb a b=true ->a=true /\ b=true.
Proof. destruct a,b;intuition discriminate. Qed.
Lemma every p cover b:checked p cover=true ->member b p ->bound b cover=true.
Proof.
 intro H. apply yesBoth in H as [H _].
 induction p;[contradiction|]. apply yesBoth in H as [A B].
 intros [->|Q];auto.
Qed.
Fixpoint pick {T} (i:nat) (l:list T):option T :=
 match l,i with [],_=>None | x::_,0=>Some x | _::t,S n=>pick n t end.
Definition advance b previous :=match contact b with Some a=>Some a|None=>previous end.
Definition held previous:=match previous with Some a=>a|None=>entry end.
Definition origin b previous:=held (advance b previous).
Lemma needed_step cover xs:forall i d,pick i xs=Some d ->needed cover d=true ->
 anyNeeded cover xs=true.
Proof.
 induction xs as [|x t IH];intros [|i] d E H;try discriminate.
 - injection E as ->. cbn [anyNeeded]. now rewrite H.
 - cbn [anyNeeded]. destruct (needed cover x);[reflexivity|exact (IH i d E H)].
Qed.
Section Flow.
Context {A B:Type} (p:Program) (m:Machine A B).
Inductive Flow (handler:Handler m):N->State m->option Site->Site->option B->Prop:=
 | stop b s previous out direction :
   member b p ->next b=[] ->
   runBlock m handler (pc b) (operations b) s=Resolved out direction ->
   Flow handler (pc b) s previous (origin b previous)
     (if returns b then Some (observe m (heap out) (registers out)) else None)
 | jump b s previous dest at_ result current direction:
   member b p ->
   runBlock m handler (pc b) (operations b) s=Resolved current direction ->
   pick direction (next b)=Some dest ->
   Flow handler dest current (advance b previous) at_ result ->
   Flow handler (pc b) s previous at_ result.
Definition run input at_ result:=Flow (primitive m) N0 (initial m input) None at_ result.
Variable cover:Boundary.
Hypothesis check:checked p cover=true.
Lemma through b previous:member b p ->
 (needed cover (pc b)=true->member (held previous) (cuts cover)) ->
 orb (returns b) (anyNeeded cover (next b))=true ->
 member (origin b previous) (cuts cover).
Proof.
 intros B0 I G. pose proof (every _ _ _ check B0) as H.
 unfold bound in H. rewrite G in H. unfold origin,advance.
 destruct (contact b);[now apply found|now apply I].
Qed.
Theorem all_paths handler at_ s prev final result :
 Flow handler at_ s prev final (Some result) ->
 (needed cover at_=true->member (held prev) (cuts cover)) ->
 member final (cuts cover).
Proof.
 intro F. remember (Some result) as answer eqn:Ans in F.
 induction F as [b s prev out direction B0 Z Done|b s prev dest tag result_ current direction B0 Term G T IH];intro I.
 - apply through;try assumption. destruct (returns b);[reflexivity|discriminate].
 - apply IH;[exact Ans|]. intro N. apply through;try assumption.
   rewrite (needed_step _ _ _ _ G N). now destruct (returns b).
Qed.
Theorem located a i output:run a i (Some output)->member i (cuts cover).
Proof.
 intro H. apply (all_paths _ _ _ _ _ _ H). intro E.
 pose proof (proj2 (yesBoth _ _ check)) as L. rewrite E in L. now apply found.
Qed.
End Flow.

Inductive Gap :=
 | ProducerDomain
 | ReaderDomain (wireOrigin:Site)
 | Fibre (valueOrigin:Site).
Definition remaining p q :=ProducerDomain::
  (map ReaderDomain (cuts p)++map Fibre (cuts q)).
Section Inversion.
Context {D W:Type} (p q:Program) (m:Machine D W) (n:Machine W D).
Variables enc dec:Boundary.
Hypothesis enc_checked:checked p enc=true.
Hypothesis dec_checked:checked q dec=true.
Definition E x i w:=run p m x i (Some w).
Definition R w j y:=run q n w j (Some y).
Definition produces x:=(exists i w,E x i w) /\ (forall i,~run p m x i None).
Definition reads w:=(exists j y,R w j y) /\ (forall j,~run q n w j None).
Definition atInput x:=produces x /\
 forall i w,E x i w -> reads w /\ forall j y,R w j y -> y=x.
Definition target:=forall (X:Type) (C:X->D) (x:X),atInput (C x).
Definition obligation g:=
 match g with
 | ProducerDomain=>forall x,produces x
 | ReaderDomain i=>forall x w,E x i w -> reads w
 | Fibre j=>forall x w y i,E x i w ->R w j y ->
       (forall z k,E z k w ->z=x) /\ (exists k,E y k w)
 end.
Definition discharged:=forall g,member g (remaining enc dec)->obligation g.
Lemma wire_site x i w:E x i w->member (ReaderDomain i) (remaining enc dec).
Proof. intro H. right. apply left_part,mapped. exact (located _ _ _ enc_checked _ _ _ H). Qed.
Lemma value_site w j y:R w j y->member (Fibre j) (remaining enc dec).
Proof. intro H. right. apply right_part,mapped. exact (located _ _ _ dec_checked _ _ _ H). Qed.
Theorem necessary:target->discharged.
Proof.
 intro T. assert (I:forall d,atInput d) by exact (T D (fun a=>a)).
 intros g _. destruct g as [|i|j].
 - intro x. exact (proj1 (I x)).
 - intros x w E0. exact (proj1 (proj2 (I x) i w E0)).
 - intros x w y i H K.
   pose proof (proj2 (proj2 (I x) i w H) j y K) as X.
   split.
   + intros z k A. pose proof (proj2 (proj2 (I z) k w A) j y K). congruence.
   + exists i. now rewrite X.
Qed.
Theorem sufficient:discharged->target.
Proof.
 intros T X C x. split;[apply (T ProducerDomain (or_introl eq_refl))|].
 intros i w H. split;[exact (T _ (wire_site _ _ _ H) _ _ H)|].
 intros j y K. destruct (T _ (value_site _ _ _ K) _ _ _ _ H K) as [U [k F]].
 exact (U _ _ F).
Qed.
Theorem exact_cover:target <-> discharged.
Proof. split;[apply necessary|apply sufficient]. Qed.

(* The witness specifies what failed. A search timeout supplies none
   of these constructors. The location is calculated from the execution. *)
Inductive Failure (x:D):Gap->Prop:=
 | encoder_missing : ~produces x ->Failure x ProducerDomain
 | reader_missing i w : E x i w -> ~reads w ->Failure x (ReaderDomain i)
 | mismatch i w j y:E x i w ->R w j y ->y<>x ->Failure x (Fibre j).
Theorem blame (X:Type) (C:X->D) x g:
 Failure (C x) g ->member g (remaining enc dec) /\ ~obligation g.
Proof.
 intros F. destruct F as [A|i w H B|i w j y H K V].
 - split;[now left|intros Z;apply A,Z].
 - split;[exact (wire_site _ _ _ H)|]. intro Z. exact (B (Z _ _ H)).
 - split;[exact (value_site _ _ _ K)|]. intro Z.
   destruct (Z _ _ _ _ H K) as [U [l A]]. exact (V (U _ _ A)).
Qed.
Definition violation x:= ~produces x \/
 exists i w,E x i w /\ (~reads w \/ exists j y,R w j y /\ y<>x).
Theorem locate (X:Type) (C:X->D) x:
 violation (C x) ->exists g,Failure (C x) g /\ member g (remaining enc dec) /\ ~obligation g.
Proof.
 intro H. assert (F:exists g,Failure (C x) g).
 { destruct H as [A|[i [w [A [B|[j [y [B N]]]]]]]].
   - eexists. now apply encoder_missing.
   - eexists. exact (reader_missing _ _ _ A B).
   - eexists. exact (mismatch _ _ _ _ _ A B N). }
 destruct F as [g W0]. exists g. split;[exact W0|exact (blame X C x g W0)].
Qed.
End Inversion.
Print Assumptions exact_cover.
Print Assumptions locate.
