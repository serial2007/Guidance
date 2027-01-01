(* Interpret the actual array loop by pointwise reads, including the
   signed lower test before subtracting the character-band base.
   The storage is local; reads outside the array are never needed. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Selection Damage Restriction ScopeBoundaries SourceLex SourceMarkup
 TokenProgram TokenIsolation TokenProjection.

Definition Histogram:=nat->nat.
Definition increment base width (counts:Histogram) c:Histogram :=
 let index:=c-base in
 if andb (Nat.leb base c) (Nat.ltb index width)
 then fun i=>if Nat.eqb i index then S (counts i) else counts i
 else counts.
Fixpoint includeUnits base width (counts:Histogram) s:Histogram:=
 match s with []=>counts | c::t=>includeUnits base width (increment base width counts c) t end.
Lemma single_slot base width counts c i:i<width ->
 increment base width counts c i=if Nat.eqb (base+i) c then S (counts i) else counts i.
Proof.
 intro I. unfold increment. destruct (Nat.eqb (base+i) c) eqn:M.
 - apply eqb_true in M. subst c. rewrite le_plus,sub_plus.
   unfold Nat.ltb. rewrite (proj1 (le_bool _ _) I). cbn [andb]. now rewrite self_equal.
 - destruct (andb _ _) eqn:G;[|reflexivity].
   destruct (Nat.eqb i (c-base)) eqn:E;[|reflexivity].
   apply andb_iff in G as [L _]. apply eqb_true in E.
   rewrite E,(split_order _ _ L),self_equal in M. discriminate.
Qed.
Lemma counted base width s:forall counts i,i<width ->
 includeUnits base width counts s i=counts i+tally (base+i) s.
Proof.
 induction s as [|c t IH];intros counts i L;[now rewrite <-plus_n_O|].
 cbn [includeUnits]. rewrite IH,single_slot by exact L.
 unfold tally. cbn [countIf]. destruct (Nat.eqb _ _);[now rewrite <-plus_n_Sm|reflexivity].
Qed.
Definition observed base width raw:=
 includeUnits base width (includeUnits base width (fun _=>0) raw) (alternatives raw).
Theorem two_channels base width raw i:i<width ->
 observed base width raw i=tally (base+i) (budget raw (entities raw) (amp raw)).
Proof.
 intro L. unfold observed,budget,alternatives. rewrite !counted,tally_join by exact L. reflexivity.
Qed.
Lemma min_same f g k :forall x i,x<i ->
 (forall j,j<i+k -> f j=g j) -> minimum f i k x=minimum g i k x.
Proof.
 induction k;intros x i X E;[reflexivity|]. cbn [minimum].
 rewrite <-plus_n_Sm in E. assert (L:i<S (i+k)) by (apply le_n_S,plus_left).
 rewrite (E i L),(E x (le_S _ _ (trans X (plus_left _ k)))).
 apply IHk;[destruct (Nat.ltb _ _);[apply le_n|apply le_S,X]|exact E].
Qed.
Definition issue base rest raw:=
 let h:=observed base (S rest) raw in
 let i:=minimum h 1 rest 0 in make (base+i) (base+S rest) (h i).
Theorem counted_search base rest raw view tail:
 Interleave raw (alternatives raw) view ->
 findText (issue base rest raw) (view++issue base rest raw++tail)=Some (length view).
Proof.
 intro E. unfold issue. cbn zeta.
 set (h:=observed base (S rest) raw).
 pose proof (minimum_bound h rest 0 1 (le_n 1)) as B.
 change (minimum h 1 rest 0<S rest) in B.
 assert (K:h (minimum h 1 rest 0)=tally (base+minimum h 1 rest 0) (budget raw (entities raw) (amp raw))) by (apply two_channels,B). rewrite K.
 apply first_reserved.
 - unfold lt. rewrite plus_n_Sm. apply plus_both;[apply le_n|exact B].
 - exact (accounted _ _ _ E _).
Qed.
Theorem agrees base rest raw :
 amp raw=true \/ any (Nat.eqb base) raw=true ->
 issue base rest raw=key base rest raw.
Proof.
 intro H. unfold issue,key,reserve. cbn zeta.
 assert (N:andb (negb (any (Nat.eqb base) raw)) (negb (amp raw))=false)
   by (destruct H as [A|A];rewrite A;now destruct (any _ raw)).
 rewrite N. unfold choose. fold (budget raw (entities raw) (amp raw)).
 set (h:=observed base (S rest) raw).
 set (f:=fun i=>tally (base+i) (budget raw (entities raw) (amp raw))).
 assert (M:minimum h 1 rest 0=minimum f 1 rest 0).
 { apply min_same;[apply le_n|]. intros j J. apply two_channels,J. }
 pose proof (minimum_bound h rest 0 1 (le_n 1)) as B.
 change (minimum h 1 rest 0<S rest) in B.
 assert (K:h (minimum h 1 rest 0)=tally (base+minimum h 1 rest 0) (budget raw (entities raw) (amp raw))) by (apply two_channels,B). rewrite K,M. reflexivity.
Qed.
Print Assumptions agrees.
Print Assumptions counted_search.
