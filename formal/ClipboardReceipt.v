(* The postcondition is computed on the actual Qt rows. Even a perfect
   marker trace cannot authorize missing runs, an image substituted for
   code, a changed language, or a move between two equal-text cells. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank
 Balance Selection Restriction Damage ScopeBoundaries ClipboardTransferProgram ClipboardIngress.
Require ReceiptSelection BandOwnership OwnerReplay PageSplice Bridge.

Definition carries i r :=
 beginRun r<=i /\ i<pastRun r /\ picture r=false /\ fixed r=true.
Theorem covered rs:forall a z,
 checkedRuns a z rs=true ->
 forall i,a<=i -> i<z ->exists r,ReceiptSelection.member r rs /\ carries i r.
Proof.
 induction rs as [|r t IH];intros a z H i L R.
 - cbn [checkedRuns] in H. assert (J:Nat.ltb a z=true) by (apply le_bool; exact (trans (le_n_S _ _ L) R)). rewrite J in H.
   discriminate.
 - cbn [checkedRuns] in H.
   assert (J:Nat.ltb a z=true) by (apply le_bool; exact (trans (le_n_S _ _ L) R)). rewrite J in H.
   destruct (Nat.leb (pastRun r) a) eqn:End.
   + destruct (IH _ _ H i L R) as [p [M G]]. exists p. split;[now right|exact G].
   + destruct (reject a r) eqn:Bad;[discriminate|].
     destruct (Nat.ltb i (pastRun r)) eqn:I.
     * exists r. split;[now left|].
       unfold carries,reject in *. apply le_bool in I.
       destruct (Nat.ltb a (beginRun r)) eqn:A;[discriminate|].
       apply less_true,le_bool in A. split;[exact (trans A L)|].
       destruct (picture r),(fixed r);try discriminate;auto.
     * apply less_true,le_bool in I.
       assert (M:Nat.min (pastRun r) z<=pastRun r).
       { destruct (BandOwnership.minimum (pastRun r) z (Nat.min (pastRun r) z)) as [K _].
         exact (proj1 (K (le_n _))). }
       destruct (IH _ _ H i (trans M I) R) as [p [T G]]. exists p. split;[now right|exact G].
Qed.

Definition actual start c b:=
 claim (observedField b) (isBlock b)
       (if isBlock b then observedText b else
        selected (observedText b) (start-origin b) (length (data c)))
       (if isBlock b then observedLabel b else []).
Definition confirmed start c b :=
 origin b<=start /\ start<=endRow b /\
 actual start c b=expected c /\
 if fenced c then start=origin b /\ continued b=false
 else length (observedText b)=endRow b-origin b /\
      start+length (data c)<=endRow b /\
      forall i,start<=i ->i<start+length (data c) ->
               exists r,ReceiptSelection.member r (fragments b) /\ carries i r.
Lemma off a b :orb a b=false <-> a=false /\ b=false.
Proof. destruct a,b;intuition discriminate. Qed.
Lemma on a : negb a=false <->a=true.
Proof. destruct a;intuition discriminate. Qed.

Theorem one start c b :delivered start c b=true ->confirmed start c b.
Proof.
 unfold delivered,confirmed. intro T.
 apply andb_iff in T as [[L U]%andb_iff [F H]%andb_iff].
 apply le_bool in L,U. apply same_field in F.
 split;[exact L|]. split;[exact U|].
 unfold actual,expected. destruct (fenced c) eqn:E.
 - destruct (blockRejected start c b) eqn:Bad;[discriminate|]. clear H. rename Bad into H. unfold blockRejected in H.
   rewrite !off,!on in H. destruct H as [[[[X B] M] C] Y].
   apply eqb_true in X. apply OwnerReplay.equal_iff in C,Y. now rewrite B,M,C,Y,F,X.
 - apply andb_iff in H as [[N B]%andb_iff [[X C]%andb_iff R]%andb_iff].
   apply eqb_true in X. apply OwnerReplay.equal_iff in C.
   assert (A:isBlock b=false) by (destruct (isBlock b);[discriminate|reflexivity]).
   rewrite A,C,F. split;[reflexivity|]. split;[exact X|]. split.
   + apply le_bool,add_within;[now apply le_bool|exact B].
   + exact (covered _ _ _ R).
Qed.
Inductive Confirmed : nat->nat->list Claim->list Site->list Observed->Prop :=
 | empty a z:Confirmed a z [] [] []
 | next a z c cs s ss b bs:
    confirmed (relocated a z s) c b ->
    Confirmed (a+(pastUnit s-fromUnit s)) (z+length (data c)) cs ss bs ->
    Confirmed a z (c::cs) (s::ss) (b::bs).
Theorem actual_output cs :forall a z ss bs,verified a z cs ss bs=true ->
 Confirmed a z cs ss bs.
Proof.
 induction cs as [|c cs IH];intros a z [|s ss] [|b bs] H;try discriminate;[constructor|].
 cbn [verified] in H. apply andb_iff in H as [C K].
 constructor;[now apply one|now apply IH].
Qed.
Definition used ss:=flat_map (fun s=>[pastUnit s-fromUnit s]) ss.
Fixpoint consumed ss:=match ss with []=>0 |s::t=>pastUnit s-fromUnit s+consumed t end.
Definition inserted cs:=length (flat_map data cs).
Theorem at_rank cs :forall prefix c suffix a z ss bs,
 Confirmed a z cs ss bs ->cs=prefix++c::suffix ->
 exists l s r before b after,ss=l++s::r /\ bs=before++b::after /\
 length l=length prefix /\ length before=length prefix /\
 confirmed (relocated (a+consumed l) (z+inserted prefix) s) c b.
Proof.
 intros prefix. revert cs. induction prefix as [|h t IH];intros cs c suffix a z ss bs H E;
 subst cs;inversion H as [|a0 z0 x rest site slots row rows C K];subst.
 - exists [],site,slots,[],row,rows. change (inserted []) with 0. cbn [consumed].
   now rewrite <-!plus_n_O.
 - destruct (IH _ c suffix _ _ _ _ K eq_refl) as [l [s [r [front [b [back [S [B [L [N R]]]]]]]]]].
   exists (site::l),s,r,(row::front),b,back.
   cbn [app length consumed]. rewrite S,B,L,N.
   unfold inserted in *. cbn [flat_map]. rewrite length_app,!assoc. auto.
Qed.
Print Assumptions one.
Print Assumptions actual_output.
Print Assumptions at_rank.

Fixpoint materialized a z cs ss bs :=
 match cs,ss,bs with
 | c::t,s::u,b::v=>
   actual (relocated a z s) c b::
     materialized (a+(pastUnit s-fromUnit s)) (z+length (data c)) t u v
 | _,_,_=>[] end.
Theorem exact_claims a z cs ss bs :
 verified a z cs ss bs=true ->
 materialized a z cs ss bs=origins cs.
Proof.
 intro V. pose proof (actual_output _ _ _ _ _ V) as H.
 clear V. induction H as [a z|a z c cs s ss b bs [_ [_ [C _]]] T IH];[reflexivity|].
 cbn [materialized]. now rewrite C,IH.
Qed.
Definition accepted (token:nat->Text) cs ss bs :=
 if andb (accept token 0 cs ss) (verified 0 0 cs ss bs)
 then Some (materialized 0 0 cs ss bs) else None.
Theorem delivered_values token cs ss bs xs :
 accepted token cs ss bs=Some xs ->
 accept token 0 cs ss=true /\ Confirmed 0 0 cs ss bs /\ xs=origins cs.
Proof.
 unfold accepted. destruct (andb _ _) eqn:E;[|discriminate].
 injection 1 as <-. apply andb_iff in E as [A B].
 split;[exact A|]. split;[now apply actual_output|now apply exact_claims].
Qed.
Print Assumptions delivered_values.
