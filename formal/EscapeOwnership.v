(* One occurrence can pay at most one outstanding requirement. Ordinary
   labels and escaped openers use the same stack. In particular a decoded
   entity cannot close an ordinary label or enter a different link. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Rank Balance Bridge MathScope EscapeKernel EscapeProgram.
Set Implicit Arguments.
Fixpoint debtOf (s:Stack):nat:=
 match s with []=>0 | m::t=>if needed m then S (debtOf t) else debtOf t end.
Fixpoint live (fs:list Frame) i :=
 match fs with []=>0 | f::t=>debtOf (atRow f i)+live t i end.

(* The slack k counts requirements that lost their matching scope.
   A positive slack is irreversible damage, even if an arbitrary future
   event sequence has the same row and punctuation again. *)
Lemma feed_preserves s n c l q a k :
 k+(debtOf s+a)<=n ->
 let '(next,m):=feed s n c l q in k+(debtOf next+a)<=m.
Proof.
 intro B. unfold feed. destruct (action _ _ _ _).
 - exact B.
 - unfold push. cbn [debtOf]. destruct (owes l q c);[|exact B].
   change (k+S (debtOf s+a)<=S n). now rewrite <-plus_n_Sm;apply le_n_S.
 - destruct s as [|x t];[exact B|]. cbn [debtOf] in B. destruct (needed x);[|exact B].
   change (k+S (debtOf t+a)<=n) in B. rewrite <-plus_n_Sm in B.
   destruct n;[inversion B|now apply le_S_n].
 - eapply trans;[|exact B]. apply plus_both;[apply le_n|]. cbn [debtOf Nat.add].
   rewrite (StringEditor.comm (debtOf s) a). apply plus_left.
Qed.
Lemma forget f t i : live t i<=live (f::t) i.
Proof. cbn [live]. rewrite StringEditor.comm. apply plus_left. Qed.
Lemma fresh_row i : debtOf (atRow enter i)=0.
Proof. unfold atRow. destruct (Nat.eqb _ _);reflexivity. Qed.
Theorem step_preserves fs debt e i k :
 k+live fs i<=debt i ->
 let '(ys,d):=update fs debt e in k+live ys i<=d i.
Proof.
 intro H. destruct e as [| | |r c l q].
 - cbn [update live]. now rewrite fresh_row.
 - destruct fs as [|f t];[exact H|].
   eapply trans;[|exact H]. apply plus_both;[apply le_n|apply forget].
 - destruct fs as [|f t];[exact H|]. cbn [update live]. rewrite fresh_row.
   eapply trans;[|exact H]. apply plus_both;[apply le_n|apply forget].
 - destruct fs as [|f t];[exact H|].
   cbn [update]. pose proof (@feed_preserves (atRow f r) (debt r) c l q (live t r) k) as P.
   destruct (feed _ _ _ _ _) as [s n] eqn:E. cbn [live]. unfold atRow,store. cbn [owner stack].
   destruct (Nat.eqb i r) eqn:R.
   + apply eqb_true in R. subst r. apply P. exact H.
   + eapply trans;[|exact H]. exact (plus_both (le_n k) (forget f t i)).
Qed.
Theorem sequence_preserves events fs debt i k :
 k+live fs i<=debt i ->
 let '(ys,d):=run fs debt events in k+live ys i<=d i.
Proof.
 revert fs debt. induction events as [|e t IH];intros fs debt H;[exact H|].
 cbn [run]. pose proof (@step_preserves fs debt e i k H) as P.
 destruct (update _ _ _) as [ys d]. exact (IH ys d P).
Qed.
Theorem no_underflow events :
 let '(fs,d):=run [enter] (fun _=>0) events in
 forall i,live fs i<=d i.
Proof.
 assert (A:forall i,0+live [enter] i<=0) by (intro;cbn [live];rewrite fresh_row;apply le_n).
 pose proof (fun i=>@sequence_preserves events [enter] (fun _=>0) i 0 (A i)) as H.
 destruct (run _ _ _). exact H.
Qed.
Theorem abandoned f t d i rest :
 0<debtOf (atRow f i) -> live (f::t) i<=d i ->
 let '(_,final):=run (f::t) d (Stop::rest) in 0<final i.
Proof.
 intros K L. assert (A:1+live t i<=d i) by (eapply trans;[|exact L];apply plus_both;[exact K|apply le_n]).
 pose proof (@sequence_preserves rest t d i 1 A) as B. cbn [run update].
 destruct (run _ _ _) as [ys b]. exact (trans (le_n_S _ _ (le_0_n _)) B).
Qed.
Theorem no_double_payment n s c l q :
 let '(_,m):=feed s n c l q in n<=S m /\ m<=S n.
Proof.
 unfold feed. destruct (action _ _ _ _).
 - split;auto using le_S,le_n.
 - destruct (owes l q c);split;auto using le_S,le_n.
 - destruct s as [|x t];[split;auto|].
   destruct (needed x),n;cbn;split;auto using le_S,le_n,le_0_n.
 - split;auto using le_S,le_n.
Qed.
Lemma closed_scope n c l q : action [] c l q<>Drop /\
 n<=snd (feed [] n c l q).
Proof.
 unfold feed,action,step,pending. destruct (opener c),(owes l q c);
 split;try discriminate;cbn;auto using le_n,le_S.
Qed.
Theorem entity_not_syntax t n escaped c :
 opener c=false ->
 feed (mark 91 true true::t) n c false escaped=(mark 91 true true::t,n).
Proof. intro H. unfold feed,action,step. now rewrite H. Qed.
Theorem nested_owned prefix x y :
 x=40 \/ x=91 ->
 let closer:=if Nat.eqb x 40 then 41 else 93 in
 feed (mark x true false::prefix) (S y) closer true false=(prefix,y).
Proof. intros [->| ->];reflexivity. Qed.
Print Assumptions no_underflow.
Print Assumptions abandoned.
Print Assumptions no_double_payment.
