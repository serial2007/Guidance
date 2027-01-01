(* The backward reservation and the forward midpoint choice must agree.
   A witness is any placement between adjacent native rows that supplies
   every requested height. The allocator constructs its own placement. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering NativeEdit StringEditor Rank Balance
 Bridge Selection Damage Restriction HighlightKernel HighlightProgram HighlightHeight
 HighlightLayout LeadingProgram.
Require BandOwnership RuleHistory FenceLookup PageProvenance PageSplice.

Inductive Fits:nat->nat->nat->list Pair->list nat->Prop:=
 | done at_ end_ n:at_+n<=end_ ->Fits at_ end_ n [] [end_]
 | followed at_ end_ n h t x xs:
   at_+n<=x ->low h<=x ->x<=high h ->Fits x end_ (want h) t xs ->
   Fits at_ end_ n (h::t) (x::xs).
Fixpoint Room pairs end_:Prop:=match pairs with
 | []=>True | h::t=>low h<=high h /\ low h+want h<=latest t end_ /\ Room t end_ end.
Lemma min_bounds a b:Nat.min a b<=a /\ Nat.min a b<=b.
Proof. apply (proj1 (BandOwnership.minimum a b _)),le_n. Qed.
Lemma fits_sub x w z:x+w<=z ->x<=z-w.
Proof.
 intro H. apply (proj1 (PageProvenance.cancel w _ _)).
 rewrite (split_order _ _ (proj1 (le_bool _ _) ltac:(rewrite comm in H;exact (trans (Rank.plus_left _ _) H)))).
 now rewrite comm.
Qed.
Lemma fits_sum x w z:x<=z-w ->w<=z -> x+w<=z.
Proof.
 intros H G. pose proof (plus_both (le_n w) H) as N.
 rewrite (split_order _ _ (proj1 (le_bool _ _) G)),comm in N. exact N.
Qed.
Lemma reserve_covers h z x:x<=high h -> x+want h<=z ->x<=reserve h z.
Proof.
 intros L R. unfold reserve. eapply trans;[|apply FenceLookup.max_r].
 apply BandOwnership.minimum. split;[exact L|now apply fits_sub].
Qed.
Lemma reserve_limited h z : low h<=high h ->low h+want h<=z ->
 reserve h z<=high h /\ reserve h z+want h<=z.
Proof.
 intros L R. unfold reserve.
 destruct (min_bounds (high h) (z-want h)) as [A B]. split;[now apply max_up|].
 apply fits_sum;[apply max_up;[now apply fits_sub|exact B]|].
 rewrite comm in R. eapply trans;[apply Rank.plus_left|exact R].
Qed.
Lemma from_any_witness a z n rows edges :
 Fits a z n rows edges -> Room rows z /\ a+n<=latest rows z.
Proof.
 intro H. induction H as [a z n L|a z n h t x xs N L R _ [B C]].
 - now split.
 - cbn [Room latest]. split.
   + split;[exact (trans L R)|]. split;[|exact B].
     exact (trans (plus_both L (le_n _)) C).
   + exact (trans N (reserve_covers _ _ _ R C)).
Qed.
Theorem allocated rows z: Room rows z ->
 forall a n,a+n<=latest rows z ->Fits a z n rows (positions rows a z n).
Proof.
 induction rows as [|h t IH];intros Q a n L;[now constructor|].
 destruct Q as [A [B R]].
 destruct (reserve_limited _ _ A B) as [X Y].
 cbn [positions latest] in L|-*.
 assert (F:Nat.max (low h) (a+n)<=place h (reserve h (latest t z)) a n).
 { unfold place. apply BandOwnership.minimum. split;[apply max_up;[apply FenceLookup.max_l|exact L]|apply FenceLookup.max_l]. }
 assert (G:place h (reserve h (latest t z)) a n<=reserve h (latest t z)) by (apply min_bounds).
 constructor.
 - exact (trans (FenceLookup.max_r _ _) F).
 - exact (trans (FenceLookup.max_l _ _) F).
 - exact (trans G X).
 - apply IH;[exact R|exact (trans (plus_both G (le_n _)) Y)].
Qed.
Theorem optimal rows a z n:
 (exists edges,Fits a z n rows edges) <->Fits a z n rows (positions rows a z n).
Proof.
 split;[intros [edges H]|intro H;eexists;exact H].
 destruct (from_any_witness _ _ _ _ _ H). now apply allocated.
Qed.
Print Assumptions optimal.

(* Even if some rows cannot reach the requested height, no one can
   take a pixel from the native area of its neighbour. *)
Fixpoint clear pairs :Prop:=match pairs with
 | []=>True | h::t=>low h<=high h /\ clear t end.
Fixpoint separates pairs edges:Prop:=match pairs,edges with
 | [],[_]=>True
 | h::t,x::xs=>low h<=x /\ x<=high h /\ separates t xs
 | _,_=>False end.
Theorem no_overlap rows : clear rows ->
 forall a z n,separates rows (positions rows a z n).
Proof.
 induction rows as [|h t IH];intros V a z n;[exact I|].
 destruct V as [L R]. cbn [positions latest separates].
 split.
 - unfold place. apply BandOwnership.minimum. split.
   + apply FenceLookup.max_l.
   + eapply trans;[apply FenceLookup.max_l|apply FenceLookup.max_l].
 - split;[|apply IH,R]. unfold place,reserve.
   eapply trans;[apply (proj1 (min_bounds _ _))|].
   apply max_up;[exact L|apply min_bounds].
Qed.
Theorem fills first past nativeTop nativePast target prefer :
 first<=nativeTop -> nativeTop<=nativePast -> nativePast<=past ->
 target<=past-first ->
 let native:=nativePast-nativeTop in
 let upRoom:=nativeTop-first in let downRoom:=past-nativePast in
 let '(up,down):=supplement native target upRoom downRoom prefer in
 up<=upRoom /\ down<=downRoom /\ native+(up+down)=Nat.max native target.
Proof.
 intros A B C T native upRoom downRoom.
 unfold supplement. cbv zeta.
 destruct (total_height upRoom downRoom (difference target native) prefer) as [U [V E]].
 split;[exact U|]. split;[exact V|]. rewrite E,difference_exact.
 assert (S:first+(upRoom+native+downRoom)=past).
 { unfold upRoom,native,downRoom. rewrite !assoc.
   now rewrite (split_order _ _ (proj1 (le_bool _ _) A)),
      (split_order _ _ (proj1 (le_bool _ _) B)),(split_order _ _ (proj1 (le_bool _ _) C)). }
 assert (D:target-native<=upRoom+downRoom).
 { apply spare. rewrite <-S in T. rewrite sub_plus in T.
   rewrite <-assoc,(comm downRoom native),assoc. exact T. }
 rewrite (smaller _ _ D). destruct (le_choice native target) as [L|L].
 - now rewrite (split_order _ _ (proj1 (le_bool _ _) L)),max_forward by assumption.
 - rewrite (PageSplice.zero_sub L),<-plus_n_O. apply both_way;[apply FenceLookup.max_l|now apply max_up].
Qed.
Print Assumptions no_overlap.
Print Assumptions fills.
