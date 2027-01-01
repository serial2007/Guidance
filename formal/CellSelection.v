(* Rectangle traversal uses logical positions. Count occurrences without
   assuming that cellAt is injective or that two payloads differ. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Damage Selection ScopeBoundaries Restriction GridCommandProgram CellCutsProgram.
Require GridCommand CellSelectionKernel.
Definition between i start count:=andb (Nat.leb start i) (Nat.ltb i (start+count)).
Lemma next_or_equal a b : Nat.eqb a b=false -> Nat.leb b a=Nat.leb (S b) a.
Proof. revert b. induction a;intros [|b] H;try discriminate;try reflexivity. apply IHa,H. Qed.
Lemma one_axis {A} (out:list A) n : forall a i,
 flat_map (fun j=>if Nat.eqb i j then out else []) (axisFrom a n)=
 if between i a n then out else [].
Proof.
 induction n as [|n IH];intros a i;unfold between in *.
 - rewrite <-plus_n_O. destruct (Nat.leb a i) eqn:L;[rewrite (less_false _ _ L)|];reflexivity.
 - cbn [axisFrom flat_map]. rewrite IH,<-plus_n_Sm. destruct (Nat.eqb i a) eqn:E.
   + apply eqb_true in E. subst i. rewrite leb_refl.
     change (Nat.leb (S a) a) with (Nat.ltb a a). rewrite never_self.
     change (Nat.ltb a (S (a+n))) with (Nat.leb a (a+n)).
     rewrite le_plus. apply append_nil.
   + rewrite (next_or_equal _ _ E). reflexivity.
Qed.
Lemma flat_join {A B} (f:A->list B) xs ys :
 flat_map f (xs++ys)=flat_map f xs++flat_map f ys.
Proof. induction xs;[reflexivity|]. cbn [flat_map app]. now rewrite IHxs,app_assoc. Qed.
Lemma flat_rows {A B C} (f:B->list C) (g:A->list B) xs :
 flat_map f (flat_map g xs)=flat_map (fun x=>flat_map f (g x)) xs.
Proof. induction xs;[reflexivity|]. cbn [flat_map]. now rewrite flat_join,IHxs. Qed.
Lemma flat_ext {A B} (f g:A->list B) xs :
 (forall x,f x=g x) -> flat_map f xs=flat_map g xs.
Proof. intro E. induction xs;[reflexivity|]. cbn [flat_map]. now rewrite E,IHxs. Qed.
Definition atHome {A} (c:Cell) (out:list A) p:=if anchorAt p c then out else [].
Lemma one_row {A} c (out:list A) r xs :
 flat_map (atHome c out) (map (fun j=>(r,j)) xs)=
 if Nat.eqb (fst (home c)) r then
  flat_map (fun j=>if Nat.eqb (snd (home c)) j then out else []) xs else [].
Proof.
 unfold atHome,anchorAt. induction xs;cbn [map flat_map];[now destruct (Nat.eqb _ _)|].
 rewrite IHxs. cbn [fst snd]. now destruct (Nat.eqb (fst (home c)) r).
Qed.
Theorem once {A} b c (out:list A):
 flat_map (atHome c out) (fieldsIn b)=if owned b c then out else [].
Proof.
 unfold fieldsIn. rewrite flat_rows.
 set (r:=fst (home c)). set (j:=snd (home c)).
 set (contents:=if between j (left b) (width b) then out else []).
 transitivity (flat_map (fun i=>if Nat.eqb r i then contents else []) (axisFrom (top b) (height b))).
 - apply flat_ext. intro x. now rewrite one_row,one_axis.
 - rewrite one_axis. unfold contents,between,owned,CellSelectionKernel.owns. fold r j.
   now destruct (Nat.leb (top b) r),(Nat.ltb r _),(Nat.leb (left b) j),(Nat.ltb j _).
Qed.
Lemma same_home p d : anchorAt p d=true -> home d=p.
Proof.
 unfold anchorAt. destruct p as [x y],(home d) as [i j]. cbn [fst snd].
 intro E. apply andb_iff in E as [L R]. now rewrite (eqb_true _ _ L),(eqb_true _ _ R).
Qed.
Definition filterHome c d:=if anchorAt (home c) d then [d] else [].
Theorem merged_once b read c:
 read (home c)=Some c ->
 flat_map (filterHome c) (flat_map (visit read) (fieldsIn b))=
 if owned b c then [c] else [].
Proof.
 intro H. rewrite flat_rows,<-once. apply flat_ext. intro p.
 unfold visit,atHome,filterHome. destruct (anchorAt p c) eqn:P.
 - apply same_home in P. subst p. rewrite H. unfold anchorAt. rewrite !self_equal. cbn [flat_map app andb]. now rewrite !self_equal.
 - destruct (read p) as [d|];[|reflexivity]. destruct (anchorAt p d) eqn:D;[|reflexivity].
   cbn [flat_map]. destruct (anchorAt (home c) d) eqn:C;[|reflexivity].
   apply same_home in D,C. rewrite <-D,C in P. unfold anchorAt in P. now rewrite !self_equal in P.
Qed.
Theorem copies_shape c :
 0<high c -> 0<wide c -> cloned c=c.
Proof.
 destruct c as [p [|[|h]] [|[|w]] a z f data];intros X Y;try inversion X;try inversion Y;reflexivity.
Qed.
Definition cutFor c:list Cut:=if Nat.eqb (beginCell c) (endCell c) then [] else [(beginCell c,endCell c)].
Inductive Ordered (stop:nat):nat->list Cut->Prop:=
| noMore : forall x, Ordered stop x []
| further : forall x a b cs,x<=a -> a<b -> b<=stop -> Ordered stop b cs -> Ordered stop x ((a,b)::cs).
Theorem collect_visits read ps : forall prior stop cs,
 collect read ps prior stop=Some cs ->
 cs=flat_map cutFor (flat_map (visit read) ps) /\ Ordered stop prior cs.
Proof.
 induction ps as [|p ps IH];intros prior stop cs;cbn [collect visit flat_map].
 - intro E. injection E as E. subst. split;[reflexivity|constructor].
 - unfold visit. destruct (read p) as [c|];[|discriminate].
   destruct (anchorAt p c);[|apply IH].
   cbn [andb flat_map app]. unfold cutFor at 1.
   destruct (Nat.eqb (beginCell c) (endCell c));[apply IH|].
   cbn [negb]. destruct (CellSelectionKernel.interval _ _ _ _) eqn:K;[|discriminate].
   destruct (collect _ _ _ _) as [tail|] eqn:T;[|discriminate]. intro E. injection E as E. subst.
   destruct (IH _ _ _ T) as [R O]. split;[now rewrite R|].
   unfold CellSelectionKernel.interval in K.
   apply andb_iff in K as [K C]. apply andb_iff in K as [A B].
   constructor;try apply le_bool;assumption.
Qed.
Theorem accepted read ready R C b limit h t:
 selectedCuts ready R C b read limit=h::t ->
 ready=true /\ validGrid R C b=true /\ Ordered limit 0 (h::t) /\
 h::t=flat_map cutFor (flat_map (visit read) (fieldsIn b)).
Proof.
 unfold selectedCuts. destruct ready,(validGrid R C b);try discriminate.
 destruct (collect _ _ _ _) eqn:E;[|discriminate]. cbn [andb]. intro T. subst l. apply collect_visits in E. tauto.
Qed.
Theorem valid_bounds start count total :
 CellSelectionKernel.axis start count total=true -> 0<count /\ start+count<=total.
Proof.
 unfold CellSelectionKernel.axis. intro E. apply andb_iff in E as [E W].
 apply andb_iff in E as [P B]. split;apply le_bool;[exact P|exact (add_within _ _ _ B W)].
Qed.
Theorem checked_action R C b :
 validGrid R C b=true ->
 top b+height b<=R /\ left b+width b<=C /\
 checkedRemoval true false true Selection R C b=
 if Nat.eqb (height b) R then
   if Nat.eqb (width b) C then ClearGrid else CutCols (left b) (width b)
 else if Nat.eqb (width b) C then CutRows (top b) (height b) else Keep.
Proof.
 intro G. unfold checkedRemoval. rewrite G,GridCommand.selection_dispatch.
 unfold validGrid in G. apply andb_iff in G as [L R']. apply valid_bounds in L,R'. cbn zeta. tauto.
Qed.
Print Assumptions merged_once.
Print Assumptions copies_shape.
Print Assumptions accepted.
Print Assumptions checked_action.
