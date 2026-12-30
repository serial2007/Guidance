(* One input-method commit. Even when the caret is inside a selection,
   the IME offset is relative to the insertion point AFTER removing the
   selection. A separate replacement owns no part of the intervening run. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Operations Rendering Schedule StringEditor NativeEdit
  Rank FenceLookup RankProgram NativeRank Selection Restriction Balance Bridge
  RankSplice Reload IMEProgram.
Set Implicit Arguments.

Definition signedOffset at_ delta p :=
  match delta with Negative n=>p+n=at_ | Offset n=>at_+n=p end.
Lemma shift_exact base delta point :
  shiftPoint base delta=Some point <-> signedOffset base delta point.
Proof.
  destruct delta as [n|n];cbn [shiftPoint signedOffset].
  - destruct (Nat.leb n base) eqn:L.
    + split.
      * intros [= <-]. rewrite comm. now apply split_order.
      * intro E. rewrite <-E,comm,sub_plus. reflexivity.
    + split;[discriminate|]. intro K. rewrite <-K,comm,le_plus in L. discriminate.
  - split;[now intros [=]|now intros ->].
Qed.

Definition boundsBySize (n:nat) (s:Selection) :=
  match anchor s,focus s with
  | Offset x,Offset y =>
    if Nat.leb (upperEdge x y) n then
      Some (lowerEdge x y,upperEdge x y-lowerEdge x y)
    else None
  | _,_=>None end.
Definition consent limit size sel delta removed put preedit p :=
  boundsBySize size sel = Some (start p,deleted p) /\
  removed=Offset (erased p) /\ signedOffset (start p) delta (target p) /\
  target p + erased p <= size-deleted p /\
  size-deleted p-erased p+put+preedit<=limit.

Lemma decrease a b : a-b<=a.
Proof.
  revert a. induction b as [|b IH];intros [|x];cbn;auto using le_n,le_S.
Qed.
Lemma room rest p n k composition limit :
  rest<=limit ->
  andb (spliceable rest p n k limit)
       (Nat.leb composition (limit-(rest-n+k)))=true <->
  p+n<=rest /\ rest-n+k+composition<=limit.
Proof.
  intro B. split.
  - intro H. apply Damage.andb_iff in H as [H C]. apply capacity in H.
    destruct H as [_ [L [R F]]]. split;apply le_bool,add_within;first [assumption|apply le_bool;assumption].
  - intros [G R]. apply Damage.andb_iff. split.
    + apply capacity. split;[exact B|]. split;[exact (trans (plus_left _ _) G)|].
      split;[apply le_bool,suffix_fits,le_bool;exact G|exact (trans (plus_left _ _) R)].
    + apply suffix_fits,le_bool;exact R.
Qed.
Theorem admissible limit n sel delta removed k pre p :
  n<=limit ->
  (resolve limit n sel delta removed k pre=Some p <->
   consent limit n sel delta removed k pre p).
Proof.
  intro H. unfold consent,resolve,boundsBySize.
  destruct (anchor sel) as [x|x], (focus sel) as [y|y];
    try (split;[discriminate|intros [E _];discriminate]).
  destruct removed as [r|r].
  { split;[reflexivity || discriminate|intros [_ [E _]];discriminate]. }
  set (a:=lowerEdge x y). set (b:=upperEdge x y).
  destruct (Nat.leb b n) eqn:U.
  2: { assert (K:Nat.ltb n b=true) by (apply le_bool;clear H;revert n U;induction b;intros [|z] E;try discriminate;apply le_n_S;auto using le_0_n).
       rewrite K. split;[discriminate|intros [E _];discriminate]. }
  rewrite (less_false _ _ U).
  set (q:=n-(b-a)).
  assert (B:q<=limit) by (eapply trans;[apply decrease|exact H]).
  split.
  - destruct (shiftPoint a delta) as [z|] eqn:E;[|discriminate].
    destruct (spliceable _ _ _ _ _) eqn:S;[|discriminate].
    destruct (Nat.leb pre (limit-(q-r+k))) eqn:P;[|discriminate].
    intro I;injection I as I;subst p. split;[reflexivity|]. split;[reflexivity|]. split;[now apply shift_exact|].
    exact (proj1 (@room q z r k pre limit B) (proj2 (Damage.andb_iff _ _) (conj S P))).
  - destruct p as [o m z k']. cbn [start deleted target erased].
    intros [[= <- <-] [[= ->] [D R]]].
    apply shift_exact in D. rewrite D.
    apply (proj2 (@room q z k' k pre limit B)) in R. apply Damage.andb_iff in R as [Q W].
    now rewrite Q,W.
Qed.

(* Apply the two authorized edits in the same old-then-post-selection
   order as the native command. Storage uses a private copy of the root. *)
Definition replaceBoth (s:Text) p v :=
  splice (splice s (start p) (deleted p) []) (target p) (erased p) v.
Lemma left_grants pre removed middle selected post v :
  let spelling := pre++removed++middle++selected++post in
  let p:=plan (length (pre++removed++middle)) (length selected) (length pre) (length removed) in
  replaceBoth spelling p v = pre++v++middle++post.
Proof.
  cbn zeta. unfold replaceBoth. cbn [start deleted target erased].
  rewrite (app_assoc removed middle (selected++post)),
          (app_assoc pre (removed++middle) (selected++post)),write_exact.
  cbn [app]. rewrite <-!app_assoc,write_exact. reflexivity.
Qed.
Lemma right_grants pre selected middle removed post v :
  let spelling := pre++selected++middle++removed++post in
  let p:=plan (length pre) (length selected) (length (pre++middle)) (length removed) in
  replaceBoth spelling p v = pre++middle++v++post.
Proof.
  cbn zeta. unfold replaceBoth. cbn [start deleted target erased].
  rewrite write_exact. cbn [app]. rewrite (app_assoc pre middle),write_exact,<-app_assoc.
  reflexivity.
Qed.
Lemma crossed_grants pre left selected right post v :
  let spelling := pre++left++selected++right++post in
  let p:=plan (length (pre++left)) (length selected) (length pre) (length (left++right)) in
  replaceBoth spelling p v = pre++v++post.
Proof.
  cbn zeta. unfold replaceBoth. cbn [start deleted target erased].
  rewrite (app_assoc pre left),write_exact. cbn [app].
  now rewrite <-app_assoc,(app_assoc left right),write_exact.
Qed.
Print Assumptions admissible.
Print Assumptions left_grants.
Print Assumptions right_grants.
Print Assumptions crossed_grants.

Definition inRange n p := start p+deleted p<=n /\ target p+erased p<=n-deleted p.
Lemma ordered a b : lowerEdge a b<=a /\ lowerEdge a b<=b /\
                   a<=upperEdge a b /\ b<=upperEdge a b.
Proof.
  unfold lowerEdge,upperEdge. destruct (Nat.leb a b) eqn:K.
  - apply le_bool in K. auto.
  - apply swap_order,le_bool in K. auto.
Qed.
Lemma bound n sel a k : boundsBySize n sel=Some (a,k) -> a+k<=n.
Proof.
  unfold boundsBySize. destruct (anchor sel) as [x|x], (focus sel) as [y|y];try discriminate.
  destruct (Nat.leb _ _) eqn:H;[|discriminate]. intros [= <- <-].
  destruct (ordered x y) as [X [_ [Y _]]].
  rewrite (split_order _ _ (proj1 (le_bool _ _) (trans X Y))). now apply le_bool.
Qed.
Theorem regions lim n sel delta k size pre p : n<=lim ->
  resolve lim n sel delta k size pre=Some p -> inRange n p.
Proof.
  intro L.
  intro R. apply (proj1 (@admissible lim n sel delta k size pre p L)) in R.
  destruct R as [Q [_ [_ [T _]]]]. split;[exact (bound n sel Q)|exact T].
Qed.
Lemma removeRoom a b n : a+b<=n -> a<=n-b.
Proof. intro H. apply le_bool,suffix_fits,le_bool. now rewrite comm. Qed.
Theorem coverBounds n p : inRange n p ->
  firstCut p<=target p /\ target p+erased p+deleted p<=endCut p /\ endCut p<=n.
Proof.
  destruct p as [a b u d]. unfold inRange,firstCut,endCut.
  cbn [start deleted target erased]. intros [A T].
  assert (G:u+d+b<=n).
  { rewrite comm. apply le_bool,add_within;[rewrite (comm a b) in A;
      apply le_bool; exact (trans (plus_left _ _) A)|now apply le_bool]. }
  destruct b as [|b].
  - cbn [Nat.eqb]. rewrite <-plus_n_O in G. rewrite <-plus_n_O. auto.
  - cbn [Nat.eqb]. destruct (ordered a u) as [_ [B _]].
    destruct (ordered a (u+d)) as [_ [_ [_ C]]]. split;[exact B|].
    split;[exact (plus_both C (le_n _))|].
    unfold upperEdge. now destruct (Nat.leb a (u+d)).
Qed.
Print Assumptions regions.
Print Assumptions coverBounds.

(* One contiguous receipt is permissible precisely where there is no
   retained interval between the two actions. The test also admits an
   insertion-only relative offset when the selection is empty. *)
Definition record (s:Text) p v :=
  if separate p then replaceBoth s p v
  else splice s (firstCut p) (endCut p-firstCut p) v.
Lemma before_removal i : forall a d s, i<=a ->
  firstn i (splice s a d [])=firstn i s.
Proof.
  induction i;intros [|a] d [|x s] H;try reflexivity;try solve [inversion H].
  - change (x::firstn i (splice s a d [])=x::firstn i s).
    f_equal. now apply IHi,le_S_n.
Qed.
Lemma after_removal a : forall i d s, a<=i ->
  skipn i (splice s a d [])=skipn (i+d) s.
Proof.
  induction a;intros i d [|x s] H.
  - unfold splice. now destruct i,d.
  - change (skipn i (skipn d (x::s))=skipn (i+d) (x::s)).
    clear H. generalize (x::s). clear x s. revert i. induction d;intros i [|x xs].
    + now rewrite <-plus_n_O.
    + now rewrite <-plus_n_O.
    + rewrite <-plus_n_Sm. now destruct i.
    + rewrite <-plus_n_Sm. apply IHd.
  - unfold splice. destruct i;[inversion H|reflexivity].
  - destruct i;[inversion H|]. exact (IHa i d s (le_S_n _ _ H)).
Qed.
Lemma erase_zero s a : splice s a 0 []=s.
Proof. unfold splice. rewrite <-plus_n_O. apply take_drop. Qed.
Theorem projected s p v : record s p v=replaceBoth s p v.
Proof.
  unfold record. destruct (separate p) eqn:E;[reflexivity|].
  destruct p as [a [|d] t k]; unfold replaceBoth,firstCut,endCut,separate in *;
    cbn [deleted start target erased Nat.eqb negb andb] in *.
  - now rewrite erase_zero,sub_plus.
  - destruct (Nat.ltb a t) eqn:X,(Nat.ltb (t+k) a) eqn:Y;try discriminate.
    apply less_true in X,Y.
    assert (Q:lowerEdge a t=t).
    { unfold lowerEdge. destruct (Nat.leb a t) eqn:A;[|reflexivity].
      apply both_way;now apply le_bool. }
    rewrite Q. unfold upperEdge. rewrite Y.
    change (splice s t (t+k+S d-t) v=splice (splice s a (S d) []) t k v).
    rewrite <-assoc,sub_plus. unfold splice at 1 2.
    rewrite before_removal,after_removal,assoc;auto;now apply le_bool.
Qed.
Print Assumptions projected.

Definition kept p := endCut p-firstCut p-deleted p-erased p.
Lemma orderedRemoval n p : inRange n p ->
  deleted p+erased p<=endCut p-firstCut p.
Proof.
  intro H. destruct (@coverBounds n p H) as [A [B C]].
  apply le_bool,suffix_fits,le_bool. rewrite (comm (deleted p) (erased p)),assoc.
  eapply trans;[|exact B]. apply plus_both;[|constructor].
  apply plus_both;[exact A|constructor].
Qed.
Lemma restore_count p n : inRange n p ->
  endCut p-firstCut p=kept p+deleted p+erased p.
Proof.
  intro H. pose proof (@orderedRemoval _ _ H) as K. unfold kept.
  set (z:=endCut p-firstCut p) in *.
  pose proof (trans (plus_left _ _) K) as B.
  assert (L:erased p<=z-deleted p) by (apply le_bool,suffix_fits,le_bool;assumption).
  rewrite (comm (z-deleted p-erased p) (deleted p)), <-assoc,
    (comm (z-deleted p-erased p)), (split_order _ _ (proj1 (le_bool _ _) L)),
    (split_order _ _ (proj1 (le_bool _ _) B)). reflexivity.
Qed.
Definition readBack p old inserted joined :=
  let n:=joined-kept p in
  selected (replaceBoth old p inserted) (target p) n.
Theorem exact_capture p s v :
  inRange (length s) p ->
  readBack p s v (kept p+length v)=v.
Proof.
  intros [A B]. unfold readBack. rewrite sub_plus. unfold replaceBoth.
  set (t:=splice s (start p) (deleted p) []).
  assert (K:length t=length s-deleted p).
  { destruct p as [a d z e]. cbn [start deleted] in A.
    unfold t,splice. cbn [start deleted app].
    rewrite length_app, (keep_length s a (proj1 (le_bool _ _) (trans (plus_left _ d) A))).
    assert (L: forall xs:Text,forall k,length (skipn k xs)=length xs-k).
    { induction xs;intros [|k];try reflexivity. apply IHxs. }
    rewrite L. rewrite (comm a d).
    assert (R:d+a<=length s) by (now rewrite comm).
    pose proof (f_equal (fun z=>z-d) (split_order _ _ (proj1 (le_bool _ _) R))) as E.
    cbn beta in E. now rewrite <-assoc,sub_plus in E. }
  assert (Q:target p<=length t).
  { rewrite K. eapply trans;[apply plus_left|exact B]. }
  unfold selected,splice.
  pose proof (drop_prefix (firstn (target p) t) (v++skipn (target p+erased p) t)) as D.
  rewrite (keep_length t _ (proj1 (le_bool _ _) Q)) in D. now rewrite D,keep_prefix.
Qed.
Print Assumptions restore_count.
Print Assumptions exact_capture.

Lemma exceeds n p : Nat.leb p n=false -> S n<=p.
Proof. revert p. induction n;intros [|p] H;try discriminate; apply le_n_S;auto using le_0_n. Qed.

(* Only the directed focus owned by the input command is moved. A
   replacement after the caret does not move it to the end of the inserted
   run. Use the position of the actual insertion for text attribution. *)
Definition rebasedPoint p k :=
  if Nat.ltb (target p+erased p) (start p) then (start p-erased p)+k
  else if Nat.leb (target p) (start p) then target p+k else start p.
Lemma caret_rule p k :
  rebasedPoint p k=imeCaret (start p) (target p) (erased p) k.
Proof.
  unfold rebasedPoint,imeCaret.
  destruct (Nat.ltb (start p) (target p)) eqn:X.
  - rewrite (earlier_bound _ _ X).
    assert (P:Nat.ltb (target p+erased p) (start p)=false).
    { apply less_false. exact (leb_chain _ _ _ (swap_order _ _ (earlier_bound _ _ X))
                                 (le_plus _ _)). }
    now rewrite P.
  - apply less_true in X. rewrite X.
    destruct (Nat.leb (start p) (target p+erased p)) eqn:L.
    + now rewrite (less_false _ _ L).
    + assert (K:Nat.ltb (target p+erased p) (start p)=true).
      { apply le_bool. exact (exceeds _ _ L). }
      now rewrite K.
Qed.
Definition finishIME d p v draft :=
  match v,erased p with
  | EmptyString,0=>placeDraft d draft
  | _,_=>placeDraft (replace d (asString (record (units (source d)) p (units v)))
                      (rebasedPoint p (size v))) draft
  end.
Definition invokeIME limit d delta removal v draft :=
  let s:=source d in
  if Nat.leb (size s) limit then
    match resolve limit (size s) (focused d) delta removal (size v) (size draft) with
    | None=>d
    | Some p=>if safeCuts s (start p) (deleted p) (target p) (erased p)
              then finishIME d p v draft else d
    end
  else d.

Lemma delta_rule origin delta : shiftPoint origin delta=relativePosition origin delta.
Proof.
  destruct delta as [n|n];[|reflexivity].
  cbn [shiftPoint relativePosition]. destruct (Nat.leb n origin) eqn:K.
  - now rewrite (less_false _ _ K).
  - assert (L:Nat.ltb origin n=true) by (apply le_bool;now apply exceeds).
    now rewrite L.
Qed.

Lemma flags rest p n k draft limit : rest<=limit ->
  andb (spliceable rest p n k limit) (Nat.leb draft (limit-(rest-n+k))) =
    andb (Nat.leb (p+n) rest) (Nat.leb (rest-n+k+draft) limit).
Proof.
  intro H. pose proof (@room rest p n k draft limit H) as E.
  destruct (andb (spliceable _ _ _ _ _) _) eqn:A.
  - destruct (proj1 E eq_refl) as [L R]. apply le_bool in L,R. now rewrite L,R.
  - destruct (andb (Nat.leb (p+n) rest) _) eqn:D;[|reflexivity].
    apply Damage.andb_iff in D as [B C]. apply le_bool in B,C.
    specialize (proj2 E (conj B C)). discriminate.
Qed.

Theorem ime_refines limit d delta removal v draft :
  invokeIME limit d delta removal v draft=relativeInput limit d delta removal v draft.
Proof.
  unfold invokeIME,relativeInput. destruct (Nat.leb (size _) limit) eqn:L;[|reflexivity].
  unfold resolve,bounds. destruct (anchor (focused d)) as [x|x], (focus (focused d)) as [y|y];try reflexivity.
  set (z:=upperEdge x y). set (a:=lowerEdge x y).
  destruct removal as [k|k];[now destruct (Nat.leb z _)|].
  destruct (Nat.leb z (size (source d))) eqn:G.
  2: { assert (U:Nat.ltb (size (source d)) z=true) by (apply le_bool;now apply exceeds).
       now rewrite U. }
  rewrite (less_false _ _ G),delta_rule. destruct (relativePosition a delta) as [p|];[|reflexivity].
  set (rest:=size (source d)-(z-a)).
  assert (K:rest<=limit) by (eapply trans;[apply decrease|now apply le_bool]).
  rewrite <-(@flags rest p k (size v) (size draft) limit K).
  destruct (spliceable _ _ _ _ _);[|reflexivity].
  destruct (Nat.leb (size draft) _) eqn:F;[|reflexivity].
  cbn [start deleted erased target andb]. destruct (safeCuts _ _ _ _ _);[|reflexivity].
  unfold finishIME. rewrite projected,caret_rule. unfold replaceBoth.
  cbn [start deleted erased target]. now destruct v,k.
Qed.
Print Assumptions ime_refines.
