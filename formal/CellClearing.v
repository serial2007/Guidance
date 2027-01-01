(* Qt may coalesce the cuts into one replacement. Both inputs of
   observe are free. A success must reconstruct every retained island
   at the recorded location, including every cell and table separator. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Damage Selection ScopeBoundaries Restriction IndexedRows Reload CellCutsProgram
 CellSelection SeriesProgram MergedRanges.
Require CellSelectionKernel.

Inductive Matches:nat->nat->list Cut->Text->Text->list Cut->Prop:=
 | finished x y rest : Matches x y [] rest rest []
 | matched x y same removed old new cs receipts :
   0<length removed ->
   Matches (x+length same+length removed) (y+length same) cs old new receipts ->
   Matches x y ((x+length same,x+length same+length removed)::cs)
      (same++removed++old) (same++new) ((y+length same,length removed)::receipts).
Lemma prefix_size a b c : Nat.leb a b=true -> Nat.leb b (a+c)=true -> b-a<=c.
Proof.
 intros A B. rewrite <-(split_order _ _ A) in B.
 generalize B. generalize (b-a). clear. intros d. induction a;[apply le_bool|exact IHa].
Qed.
Lemma cut_values x a b old :
 CellSelectionKernel.interval x a b (x+length old)=true ->
 exists l d:Text,old=l++d++skipn (b-x) old /\ l=firstn (a-x) old /\
 a=x+length l /\ b=a+length d /\ 0<length d.
Proof.
 unfold CellSelectionKernel.interval. intro G.
 apply andb_iff in G as [G C]. apply andb_iff in G as [A B].
 assert (E:Nat.leb a b=true) by (apply le_bool; exact (trans (le_S a a (le_n a)) (proj2 (le_bool _ _) B))).
 pose proof (split_order _ _ A) as L. pose proof (split_order _ _ E) as D.
 assert (T:b-x=(a-x)+(b-a)).
 { pose proof (sub_plus x ((a-x)+(b-a))) as H. now rewrite assoc,L,D in H. }
 assert (Z:Nat.leb (b-x) (length old)=true).
 { apply le_bool. apply prefix_size;[exact (leb_chain _ _ _ A E)|exact C]. }
 rewrite T in Z.
 pose proof (leb_chain _ _ _ (le_plus _ _) Z) as J.
 assert (F:Nat.leb (b-a) (length (skipn (a-x) old))=true).
 { rewrite (consumed _ _ J). clear -Z. generalize Z. generalize (length old),(b-a),(a-x).
   intros n m k. revert n. induction k;intros [|n] H;try discriminate;try exact (IHk _ H);
    exact H. }
 exists (firstn (a-x) old),(selected old (a-x) (b-a)).
 unfold selected. rewrite (keep_length _ _ J),(keep_length _ _ F),T,skip_sum.
 rewrite !take_drop. repeat split;try congruence.
 destruct (b-a) eqn:R;[|apply le_n_S,le_0_n].
 rewrite <-plus_n_O in D. subst b. now rewrite never_self in B.
Qed.

Theorem accepted_iff cs : forall x y old new issued,
 observe cs x y old new=Some issued <-> Matches x y cs old new issued.
Proof.
 induction cs as [|[a b] cs IH];intros x y old new issued;split.
 - cbn [observe]. destruct (sameText old new);[|discriminate]. intro E. injection E as E. subst. constructor.
 - intro M. inversion M;subst. cbn [observe]. destruct (sameText new new);congruence.
 - cbn [observe]. destruct (CellSelectionKernel.interval _ _ _ _) eqn:K;[|discriminate].
   destruct (Nat.leb _ _) eqn:N;[|discriminate].
   destruct (sameText _ _) as [S|];[|discriminate].
   destruct (observe _ _ _ _ _) as [more|] eqn:O;[|discriminate].
   intro E. injection E as E. subst issued. apply IH in O.
   destruct (cut_values _ _ _ _ K) as [l [d [H [F [A [B P]]]]]].
   assert (L:length l=a-x) by now rewrite F,S,(keep_length _ _ N).
   assert (D:length d=b-a) by (rewrite B,sub_plus;reflexivity).
   assert (T:new=l++skipn (a-x) new) by now rewrite F,S,take_drop.
   pose proof (matched x y l d (skipn (b-x) old) (skipn (a-x) new) cs more P) as R. rewrite <-A,<-B,L,D,<-H,<-T in R. exact (R O).
 - intro M. inversion M;subst. cbn [observe].
   unfold CellSelectionKernel.interval. rewrite !length_app,!assoc.
   rewrite !le_plus. match goal with H:0<length ?d |- context [Nat.ltb ?i (?i+length ?d)] =>
      assert (K:Nat.ltb i (i+length d)=true) by (destruct (length d);[inversion H|rewrite <-plus_n_Sm;apply le_plus]);
      rewrite K end.
   cbn [andb]. rewrite <-assoc, !sub_plus, le_plus, keep_prefix,keep_prefix,drop_prefix,
     skip_sum,drop_prefix,drop_prefix.
   destruct (sameText _ _);[|congruence]. rewrite assoc. rewrite (proj2 (IH _ _ _ _ _) ltac:(eassumption)),sub_plus. reflexivity.
Qed.

Lemma physical x y cs old new rs :
 Matches x y cs old new rs ->
 forall front back,length front=x ->
 erase cs (front++old++back)=front++new++back.
Proof.
 intro M. induction M;intros front back F;[reflexivity|]. subst x.
 cbn [erase]. rewrite sub_plus.
 specialize (IHM (front++same++removed) back ltac:(rewrite !length_app,assoc;reflexivity)).
 rewrite <-!app_assoc in IHM. rewrite <-!app_assoc,IHM.
 rewrite (app_assoc front same),<-length_app,write_exact. cbn [app]. now rewrite <-app_assoc.
Qed.
Lemma logical x y cs old new rs :
 Matches x y cs old new rs ->
 forall front back,length front=y ->
 issue rs (front++old++back)=front++new++back.
Proof.
 intro M. induction M;intros front back F;[reflexivity|]. subst y.
 cbn [issue]. rewrite <-!app_assoc,!(app_assoc front same),<-length_app,write_exact.
 cbn [app]. apply IHM,length_app.
Qed.
Theorem same_operation start cs old new h tail front back:
 length front=start ->
 admit true true false cs start old new=Some (h,tail) ->
 erase cs (front++old++back)=front++new++back /\
 issue (h::tail) (front++old++back)=front++new++back.
Proof.
 intros F. unfold admit. destruct (observe cs start start old new) as [[|p t]|] eqn:E;try discriminate.
 intro H. injection H as H K. subst. apply accepted_iff in E.
 split;[eapply physical|eapply logical];eauto.
Qed.
Lemma always_projects stop x cuts : Ordered stop x cuts ->
 forall y old,stop=x+length old ->
 exists new changes, Matches x y cuts old new changes.
Proof.
 intro O. induction O as [x|x a b cs A B C O IH];intros y old E.
 - exists old,([]:list Cut). constructor.
 - assert (K:CellSelectionKernel.interval x a b (x+length old)=true).
   { rewrite <-E. unfold CellSelectionKernel.interval,Nat.ltb.
     rewrite (proj1 (le_bool _ _) A),(proj1 (le_bool _ _) B),(proj1 (le_bool _ _) C). reflexivity. }
   destruct (cut_values _ _ _ _ K) as [l [d [T [_ [L [D P]]]]]].
   set (r:=skipn (b-x) old) in *. assert (R:stop=b+length r).
   { rewrite E,T,!length_app,D,L,!assoc. reflexivity. }
   destruct (IH (y+length l) r R) as [new [changes M]].
   exists (l++new),((y+length l,length d)::changes).
   rewrite T,D,L. constructor;[exact P|]. now rewrite <-L,<-D.
Qed.
Theorem planned ready R C b read old :
 let cuts:=selectedCuts ready R C b read (length old) in
 exists changes,observe cuts 0 0 old (erase cuts old)=Some changes /\
 issue changes old=erase cuts old.
Proof.
 intro cuts. assert (O:Ordered (length old) 0 cuts).
 { unfold cuts. destruct (selectedCuts ready R C b read (length old)) as [|p t] eqn:E;[constructor|].
   apply accepted in E. tauto. }
 destruct (always_projects _ _ _ O 0 old eq_refl) as [out [rs M]].
 pose proof (physical _ _ _ _ _ _ M [] [] eq_refl) as E.
 pose proof (logical _ _ _ _ _ _ M [] [] eq_refl) as L.
 cbn [app] in E,L. rewrite !append_nil in E,L. exists rs. rewrite E.
 split;[apply accepted_iff,M|exact L].
Qed.
Print Assumptions planned.
Print Assumptions same_operation.
