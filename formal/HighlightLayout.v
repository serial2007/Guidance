(* Frame-local character backgrounds and IME holes. Integer sizes are
   observed after rounding the real visual-line bounds, not glyph boxes. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Bridge Selection Damage Restriction HighlightKernel HighlightHeight HighlightProgram.
Require PageSplice Adjacent DelimiterCuts.

Lemma base rows:forall n,n<=tallest rows n.
Proof.
 induction rows as [|[intrinsic h] t IH];intro n;[constructor|].
 cbn [tallest]. eapply trans;[|apply IH]. destruct intrinsic;[constructor|].
 destruct (Nat.ltb _ _) eqn:E;[apply le_bool in E;exact (PageSplice.weak E)|constructor].
Qed.
Lemma barrier rows:forall n z,n<=z ->
 (forall h,DelimiterCuts.In (false,h) rows ->h<=z) ->tallest rows n<=z.
Proof.
 induction rows as [|[intrinsic h] t IH];intros n z B H;[exact B|].
 cbn [tallest]. apply IH.
 - destruct intrinsic;[exact B|]. destruct (Nat.ltb _ _);[apply H;now left|exact B].
 - intros x K. apply H;now right.
Qed.
Theorem maximum rows:forall h n,
 DelimiterCuts.In (false,h) rows -> h<=tallest rows n.
Proof.
 induction rows as [|[intrinsic h] t IH];intros x n H;[contradiction|].
 cbn [tallest]. destruct H as [E|K];[|now apply IH].
 injection E as -> ->. cbn [fst snd]. destruct (Nat.ltb n x) eqn:E;[apply base|].
 apply less_true,le_bool in E. exact (trans E (base t n)).
Qed.
Theorem aligned rows h upRoom downRoom baseline :
 DelimiterCuts.In (false,h) rows ->
 let wanted:=tallest rows 0 in
 let '(up,down):=supplement h wanted upRoom downRoom baseline in
 up<=upRoom /\ down<=downRoom /\ h+(up+down)<=wanted /\
 (wanted-h<=upRoom+downRoom -> h+(up+down)=wanted).
Proof.
 intro M. cbn [supplement]. fold (tallest rows 0).
 set (target:=tallest rows 0).
 pose proof (maximum _ h 0 M) as P. fold target in P.
 pose proof (total_height upRoom downRoom (difference target h) baseline) as T.
 cbv zeta in T. destruct T as [U [V E]]. split;[exact U|]. split;[exact V|].
 rewrite E,difference_exact. pose proof (split_order _ _ (proj1 (le_bool _ _) P)) as K.
 split.
 - eapply trans;[apply plus_both;[constructor|apply (proj1 (bounded _ _))]|]. now rewrite K.
 - intro R. now rewrite (smaller _ _ R),K.
Qed.

Definition clear (i k:nat) (r:Paired):=snd r<=i \/ i+k<=fst r.
Definition piece a z r:=a<=fst r /\ fst r<snd r /\ snd r<=z.
Theorem protected a z i k object r :
 0<k ->DelimiterCuts.In r (strips a z object (Some (i,k))) ->
 object=false /\ piece a z r /\ clear i k r.
Proof.
 intros P. unfold strips,ordinary.
 destruct object;[contradiction|]. cbn [negb andb].
 destruct (Nat.ltb a z) eqn:E;[|contradiction]. apply le_bool in E.
 destruct k as [|n];[inversion P|]. cbn [Nat.eqb orb].
 destruct (Nat.leb z i) eqn:R.
 - apply le_bool in R. intros [<-|T];[|contradiction]. unfold piece,clear. cbn. auto.
 - apply PageSplice.opposite in R. destruct (Nat.leb (i+S n) a) eqn:L.
   + apply le_bool in L. intros [<-|T];[|contradiction]. unfold piece,clear. cbn. auto.
   + apply PageSplice.opposite in L. cbn [orb].
     destruct (Nat.ltb a i) eqn:A,(Nat.ltb (i+S n) z) eqn:B;
       cbn [app DelimiterCuts.In];try contradiction;
       try apply le_bool in A;try apply le_bool in B;
       intros H;destruct H as [<-|H];try solve [contradiction|
         unfold piece,clear;cbn;repeat split;auto using PageSplice.weak].
     destruct H as [<-|H];[|contradiction]. unfold piece,clear;cbn;repeat split;auto using PageSplice.weak.
Qed.
Print Assumptions aligned.
Print Assumptions protected.

Definition total spans:=fold_right (fun r acc=>snd r+acc) 0 (spans:list Paired).
Fixpoint safe i k spans:=match spans with
 | []=>True
 | (a,n)::t=>0<n /\ (a+n<=i \/ i+k<=a) /\ safe i k t end.
Theorem exact_ime_gap a n i k:
 0<k -> let ranges:=outside a n (Some (i,k)) in
 total ranges=n /\ safe i k ranges /\
 (n>0 -> ranges<>[]).
Proof.
 intro K. unfold outside. destruct n as [|n];[split;[reflexivity|split;[exact I|intro E;inversion E]]|].
 destruct k as [|k];[inversion K|]. cbn [Nat.eqb orb].
 destruct (Nat.leb (a+S n) i) eqn:E.
 - apply le_bool in E. cbn [total safe fold_right snd]. rewrite <-plus_n_O. split;[reflexivity|].
   split;[split;[apply le_n_S,le_0_n|auto]|discriminate].
 - apply PageSplice.opposite in E.
   destruct (Nat.ltb a i) eqn:X.
   + apply le_bool in X. assert (A:a<=i) by now apply PageSplice.weak.
     assert (U:i-a<S n).
     { apply (proj1 (PageSplice.plus_lt a _ _)). now rewrite (split_order _ _ (proj1 (le_bool _ _) A)). }
     assert (F:forall x y,x<y ->0<y-x).
     { intros x y L. destruct (Nat.leb (y-x) 0) eqn:P;[|now apply PageSplice.opposite].
       apply le_bool in P. pose proof (plus_both (le_n x) P) as V.
       rewrite (split_order _ _ (proj1 (le_bool _ _) (PageSplice.weak L))),<-plus_n_O in V.
       exfalso. exact (no_cycle (trans L V)). }
     cbn [safe total fold_right snd]. rewrite <-plus_n_O.
     split;[apply split_order,le_bool,PageSplice.weak,U|].
     split;[|discriminate]. split;[now apply F|]. split;[left;now rewrite (split_order _ _ (proj1 (le_bool _ _) A))|].
     split;[now apply F|]. split;[right;constructor|exact I].
   + apply less_true,le_bool in X. cbn [safe total fold_right snd]. rewrite <-plus_n_O.
     split;[reflexivity|]. split;[|discriminate]. split;[apply le_n_S,le_0_n|].
     split;[right;now apply plus_both|exact I].
Qed.
Print Assumptions exact_ime_gap.
