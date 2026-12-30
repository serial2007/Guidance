(* Admission at the LF-normalized source index. Negative signed values
   are None, independently of their magnitude. The original need not be
   well formed. The UTF-16 check in this adapter concerns only NEW units. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Native Kernel Operations Rendering StringEditor NativeEdit
  Selection Restriction Rank FenceLookup RankProgram NativeRank Balance Bridge
  RowIntervals RetainedRows Edges AddressProgram Address WeightedRows.
Set Implicit Arguments.

Lemma rem_fits size n limit : size<=limit -> size-n<=limit.
Proof.
  intro H. assert (B:size-n<=size).
  { clear H. revert size. induction n;intros [|s];try solve [constructor|apply le_0_n].
    exact (le_S _ _ (IHn s)). }
  exact (trans B H).
Qed.
Lemma next_diff base limit :
  base<=limit -> S limit-base=S (limit-base).
Proof.
  revert limit. induction base;intros [|lim] H;try solve [reflexivity|inversion H].
  exact (IHbase lim (le_S_n _ _ H)).
Qed.
Lemma available capacity start n :
  start<=capacity ->
  Nat.leb (S capacity-start) n=false <-> start+n<=capacity.
Proof.
  intro H. rewrite (next_diff H).
  change (Nat.ltb (capacity-start) n=false <-> start+n<=capacity).
  split.
  - intro L. apply less_true in L. apply le_bool,add_within;[now apply le_bool|assumption].
  - intro L. apply less_false,suffix_fits. now apply le_bool.
Qed.
Theorem admissible limit size start count v : size<=limit ->
  inRange limit size start count v=true <->
  match start,count with
  | Some a,Some n=>a<=size /\ n<=size-a /\ size-n+length v<=limit /\
                    includesCR v=false /\ scalarInput v=true
  | _,_=>False
  end.
Proof.
  intro H. destruct start as [a|],count as [n|];try (split;[discriminate|contradiction]).
  cbn [inRange]. split.
  - destruct (Nat.ltb size a) eqn:A,(Nat.ltb (size-a) n) eqn:B,
      (Nat.leb (S limit-(size-n)) (length v)) eqn:C,(includesCR v) eqn:D;try discriminate.
    apply less_true,le_bool in A,B. apply (available _ (rem_fits n H)) in C. auto.
  - intros [A [B [C [D E]]]].
    rewrite (less_false _ _ (proj1 (le_bool _ _) A)), (less_false _ _ (proj1 (le_bool _ _) B)).
    rewrite (proj2 (available _ (rem_fits n H)) C),D,E. reflexivity.
Qed.
Print Assumptions admissible.

Definition leftUnit (s:Text) := get s (length s-1).
Definition rightUnit (s:Text) := get s 0.
Lemma get_after a b n : get (a++b) (length a+n)=get b n.
Proof.
  unfold get. induction a as [|x xs IH];[reflexivity|].
  cbn [app length Nat.add skipn]. apply IH.
Qed.
Lemma last_one (p:Text) c : leftUnit (p++[c])=c.
Proof. unfold leftUnit,get. rewrite length_app,cancel_end,drop_prefix. reflexivity. Qed.
Lemma left_cons u x xs : leftUnit (u::x::xs)=leftUnit (x::xs).
Proof.
  unfold leftUnit,get. cbn [length Nat.sub skipn].
  now destruct (length xs).
Qed.
Lemma first_cons u xs : rightUnit (u::xs)=u.
Proof. reflexivity. Qed.
Lemma end_shape p :
  fst (startAt p)=[] -> snd (startAt p)=p.
Proof.
  induction p as [|x xs IH];[reflexivity|].
  cbn [startAt]. destruct (startAt xs) as [[|y ys] z].
  - destruct (Nat.eqb x LF);[discriminate|]. intro. cbn [snd] in *. specialize (IH eq_refl). now subst z.
  - now destruct (Nat.eqb x LF).
Qed.
Lemma final_segment p :
  fst (startAt p)<>[] ->
  exists pre,p=pre++LF::snd (startAt p).
Proof.
  induction p as [|x xs IH];[contradiction|].
  pose proof (end_shape xs) as Z. cbn [startAt].
  destruct (startAt xs) as [[|y ys] z] eqn:P; destruct (Nat.eqb x LF) eqn:X.
  - intro. apply eqb_true in X. exists []. cbn [snd app].
    cbn [snd] in Z. now rewrite (Z eq_refl),X.
  - contradiction.
  - intro. destruct (IH ltac:(discriminate)) as [q E]. exists (x::q).
    cbn [app snd] in *. now f_equal.
  - intro. destruct (IH ltac:(discriminate)) as [q E]. exists (x::q).
    cbn [app snd] in *. now f_equal.
Qed.
Lemma left_owner p :
  high (leftUnit p)=high (leftUnit (snd (startAt p))).
Proof.
  destruct (fst (startAt p)) eqn:E.
  - now rewrite (end_shape _ E).
  - destruct (final_segment p ltac:(rewrite E;discriminate)) as [q H].
    remember (snd (startAt p)) as line. clear Heqline E. subst p.
    destruct line as [|x xs].
    + rewrite last_one. reflexivity.
    + induction q;[cbn [app];now rewrite left_cons|].
      destruct q;cbn [app] in *;now rewrite left_cons.
Qed.
Lemma right_owner r : low (rightUnit r)=low (rightUnit (headRow (split r))).
Proof.
  destruct r as [|x xs];[reflexivity|].
  change (low x=low (rightUnit (headRow (prepend x (split xs))))).
  unfold prepend. destruct (Nat.eqb x LF) eqn:E;[apply eqb_true in E;now subst|reflexivity].
Qed.

Lemma earlier_unit p (s:Text) z : p<length s -> get (s++z) p=get s p.
Proof. revert s. induction p; intros [|u us] K;try inversion K;try reflexivity; apply IHp;now apply le_S_n. Qed.
Lemma cut_units l r :
  cutsPair (l++r) (length l) = andb (high (leftUnit l)) (low (rightUnit r)).
Proof.
  destruct l as [|x xs];[reflexivity|].
  unfold cutsPair. rewrite length_app.
  destruct r as [|y ys].
  - rewrite <-plus_n_O,never_self. now destruct (high (leftUnit (x::xs))).
  - assert (E:forall p t, Nat.ltb p (p+S t)=true).
    { intros p t. rewrite <-plus_n_Sm. exact (proj1 (le_bool _ _) (le_n_S _ _ (plus_left p t))). }
    cbn [length] in *. rewrite E.
    assert (A:get ((x::xs)++y::ys) (S (length xs))=y).
    { unfold get. change (match skipn (length (x::xs)) ((x::xs)++y::ys)
          with []=>0 | h::_=>h end=y). now rewrite drop_prefix. }
    rewrite A,earlier_unit;[reflexivity|]. cbn [length].
    replace (S(length xs)-1) with (length xs) by (now destruct (length xs)). apply le_n.
Qed.
Theorem split_in_row l r :
  let left:=snd (startAt l) in
  let right:=headRow (split r) in
  cutsPair (left++right) (length left)=cutsPair (l++r) (length l).
Proof. cbn zeta. rewrite !cut_units. now rewrite <-left_owner,<-right_owner. Qed.
Print Assumptions split_in_row.

Lemma left_noCR p : includesCR p=false -> Nat.eqb (leftUnit p) 13=false.
Proof.
  induction p as [|x xs IH];[reflexivity|].
  cbn [includesCR]. destruct (Nat.eqb x 13) eqn:E;[discriminate|].
  destruct xs as [|a t].
  - intro. change (Nat.eqb x 13=false). assumption.
  - rewrite left_cons. apply IH.
Qed.
Lemma seam_on_logical p r :
  includesCR p=false -> seam (p++r) (length p)=negb (cutsPair (p++r) (length p)).
Proof.
  intro C. destruct p as [|x xs];[reflexivity|].
  destruct r as [|y ys].
  - assert (Z:forall v:Text,v++[]=v) by (induction v;cbn;congruence).
    rewrite Z. unfold seam,cutsPair. rewrite self_equal,never_self. reflexivity.
  - set (p:=x::xs). unfold seam,cutsPair. rewrite length_app,not_beyond_start.
    assert (T:Nat.ltb (length p) (length p+length (y::ys))=true).
    { cbn [length]. rewrite <-plus_n_Sm. apply le_bool,le_n_S,plus_left. }
    assert (D:Nat.eqb (length p) (length p+length (y::ys))=false).
    { destruct (Nat.eqb _ _) eqn:H;[|reflexivity]. apply eqb_true in H.
      rewrite <-H,never_self in T. discriminate. }
    assert (E:get (p++y::ys) (length p-1)=leftUnit p).
    { unfold leftUnit. apply earlier_unit. unfold p. cbn [length].
      replace (S(length xs)-1) with (length xs) by (now destruct (length xs)). constructor. }
    fold p in C.
    rewrite T,D,E,(left_noCR _ C). unfold intactBoundary.
    now destruct (Nat.eqb (length p) 0), (andb (high _) (low _)).
Qed.

Require Import Reload SourceRows IndexedRows DirectUpdate RankSplice.
Definition atCut s a :=
  let l:=firstn a s in let r:=skipn a s in
  cutsPair (snd (startAt l)++headRow (split r)) (length (snd (startAt l))).
Lemma cleared s : includesCR s=false ->
  forall n, includesCR (firstn n s)=false.
Proof.
  induction s as [|x xs IH];intro H;intros [|n];try reflexivity.
  cbn [includesCR] in H. cbn [includesCR firstn].
  destruct (Nat.eqb x 13);[discriminate|]. now apply IH.
Qed.
Lemma cut_agrees s n : includesCR s=false -> n<=length s ->
  negb (atCut s n)=seam s n.
Proof.
  intros C L. unfold atCut.
  pose proof (@seam_on_logical (firstn n s) (skipn n s) (cleared _ C n)) as K.
  rewrite take_drop,(keep_length s n (proj1 (le_bool _ _) L)) in K.
  rewrite K,split_in_row,take_drop,(keep_length s n (proj1 (le_bool _ _) L)).
  reflexivity.
Qed.
Definition fitInput v := andb (negb (includesCR v)) (scalarInput v).
Definition admit limit raw a n v :=
  andb (inRange limit (length raw) (Some a) (Some n) v)
       (negb (orb (atCut raw a) (atCut raw (a+n)))).
Theorem checks limit s a n v :
  size s<=limit -> includesCR (units s)=false ->
  admit limit (units s) a n (units v)=true <->
  fitInput (units v)=true /\ writable limit s a n v=true.
Proof.
  intros L C. unfold admit,writable,fitInput,StringEditor.endpoints,size in *.
  split.
  - intro K. apply Damage.andb_iff in K. destruct K as [K D].
    apply (admissible _ _ _ L) in K.
    destruct K as [A [B [T [P Q]]]].
    assert (N:a+n<=length (units s)) by (apply le_bool,add_within;now apply le_bool).
    assert (W: spliceable (length (units s)) a n (length (units v)) limit=true).
    { apply capacity. auto. }
    rewrite W,P,Q,<- (cut_agrees _ C A),<-(cut_agrees _ C N).
    now destruct (atCut (units s) a),(atCut (units s) (a+n)).
  - intros [F K]. apply Damage.andb_iff in K. destruct K as [K D].
    apply capacity in K. destruct K as [_ [A [B T]]].
    assert (N:a+n<=length (units s)) by (apply le_bool,add_within;now apply le_bool).
    apply Damage.andb_iff. split.
    + apply (admissible _ _ _ L). destruct (includesCR (units v)),(scalarInput (units v));auto;discriminate.
    + rewrite <- (cut_agrees _ C A),<-(cut_agrees _ C N) in D.
      now destruct (atCut (units s) a),(atCut (units s) (a+n)).
Qed.

(* Explicitly separate the public call from internal preconditions.
   Out-of-bounds or malformed arguments do not consume the next step.
   Equal input can retain the physical root, independent of its contents. *)
(* Quantify over observations of the same row surgery. Each must
   independently establish the complete local-installation lemma. *)
Section ObserveIndex.
Context {Tag Representation:Type}.
Variable describesIndex : Tag->Text->Representation->Prop.
Variable updateIndex : Tag->nat->Representation->Text->Text->Text->Text->option Representation.
Hypothesis update_exact : forall pred limit t l old v r,
  describesIndex pred (l++old++r) t ->
  S (length (l++old++r))<=limit -> S (length (l++v++r))<=limit ->
  exists u,updateIndex pred limit t l old v r=Some u /\
           describesIndex pred (l++v++r) u.

Definition addressed pred limit d sel v tree :=
  let s:=units (source d) in
  match bounds (source d) sel with
  | None=>Some tree
  | Some (a,n)=>
    if admit limit s a n (units v) then
      if sameText (selected s a n) (units v) then Some tree else
      updateIndex pred (S limit) tree (firstn a s) (selected s a n) (units v) (skipn (a+n) s)
    else Some tree
  end.
Definition respond limit d sel v :=
  if fitInput (units v) then issue limit d sel v else d.
Definition ready pred limit d tree :=
  describesIndex pred (units (source d)) tree /\ size (source d)<=limit /\ includesCR (units (source d))=false.
Lemma no_cr_join a b : includesCR (a++b)=orb (includesCR a) (includesCR b).
Proof. induction a;[reflexivity|]. cbn [app includesCR]. rewrite IHa. now destruct (Nat.eqb a 13). Qed.
Lemma rest_clear s n : includesCR s=false -> includesCR (skipn n s)=false.
Proof.
  intro H. pose proof (no_cr_join (firstn n s) (skipn n s)) as Q.
  rewrite take_drop,H in Q. now destruct (includesCR (firstn n s)), (includesCR (skipn n s)).
Qed.
Theorem raw_call pred limit d sel v t :
  ready pred limit d t ->
  exists next, addressed pred limit d sel v t=Some next /\
               ready pred limit (respond limit d sel v) next.
Proof.
  intros [I [L C]]. unfold addressed,respond.
  rewrite issue_refines. unfold change.
  destruct (bounds _ _) as [[a n]|] eqn:B.
  2: { destruct (fitInput _);exists t;unfold ready;auto. }
  pose proof (@checks limit (source d) a n v L C) as E.
  destruct (admit _ _ _ _ _) eqn:A.
  2: { exists t. destruct (fitInput _),(writable _ _ _ _ _);unfold ready;try tauto.
       destruct E as [_ K]. specialize (K (conj eq_refl eq_refl)). discriminate. }
  destruct (proj1 E eq_refl) as [F W]. rewrite F,W.
  set (s:=units (source d)) in *. set (l:=firstn a s). set (r:=skipn (a+n) s).
  set (x:=selected s a n). pose proof (decompose_at s a n) as J.
  fold l x r in J. fold l x r.
  unfold ready,size,source. cbn [replace currentEnd textOf]. rewrite valid_splice.
  set (z:=units v) in *. fold (source d) s l r.
  destruct (sameText x z) as [Y|Y].
  - exists t. rewrite <-Y,<-J. split;[reflexivity|]. exact (conj I (conj L C)).
  - unfold writable in W. apply Damage.andb_iff in W. destruct W as [G _].
    pose proof (@size_at a n s z limit G) as Z. fold l r in Z.
    assert (O:describesIndex pred (l++x++r) t) by (now rewrite <-J).
    assert (P:S(length (l++x++r))<=S limit) by (rewrite <-J; now apply le_n_S).
    destruct (@update_exact pred (S limit) t l x z r O P (le_n_S _ _ Z)) as [next [D N]].
    exists next. split;[exact D|]. split;[exact N|]. split;[assumption|].
    unfold fitInput in F. unfold l,r. rewrite !no_cr_join,(cleared _ C),(rest_clear _ _ C).
    now destruct (includesCR z).
Qed.
Print Assumptions checks.
Print Assumptions raw_call.

(* Adaptive choices can depend on the complete document after each
   intermediate call. Prefixes ending in a rejected call are included. *)
Inductive Actions :=
| Done
| Raw (sel:Selection) (payload:string) (next:Document->Actions).
Fixpoint result limit d actions :=
  match actions with
  | Done=>d
  | Raw sel value k=>let after:=respond limit d sel value in result limit after (k after)
  end.
Fixpoint applyIndex pred limit d tree actions :=
  match actions with
  | Done=>Some tree
  | Raw sel value k=>
    match addressed pred limit d sel value tree with
    | None=>None
    | Some t=>let after:=respond limit d sel value in applyIndex pred limit after t (k after)
    end
  end.
Theorem after_inputs pred limit commands : forall d t, ready pred limit d t ->
  exists next, applyIndex pred limit d t commands=Some next /\
               ready pred limit (result limit d commands) next.
Proof.
  induction commands as [|sel payload k IH]; intros d t H.
  - exists t. now split.
  - destruct (@raw_call pred limit d sel payload t H) as [u [E R]].
    cbn [applyIndex result]. rewrite E. apply IH. assumption.
Qed.
End ObserveIndex.
Theorem position_and_pair m limit d commands :
  size (source d)<=limit -> includesCR (units (source d))=false ->
  let pred:=closesLine boundary m in
  let out:=units (source (result limit d commands)) in
  exists tree next,
    build (map (item pred) (physical (units (source d))))=Some tree /\
    applyIndex updated pred limit d tree commands=Some next /\
    floorBound (levels next) <= S(S(length out)) /\
    forall l r, out=l++r ->
      let k:=length (fst (startAt l)) in
      rowAt next (Some (length l))=Some k /\
      position next (Some k)=Some (length l-length (snd (startAt l))) /\
      earliest m k (physical (snd (startAt l)++r)) (nativeSearch next 0 k) /\
      snd (byUnit next (length l) 0)+snd (byRank next k 0)+visits next 0 k
        <= levels next+levels next+four (levels next).
Proof.
  intros L C pred out. destruct (started pred (units (source d))) as [t [A I]].
  destruct (@after_inputs _ _ holds updated after_splice pred limit commands d t (conj I (conj L C))) as [u [B [U _]]].
  fold out in U. destruct (coherent U) as [D [Bal F]].
  exists t,u. split;[assumption|]. split;[assumption|]. split.
  - pose proof (height_bound (full_height _ Bal)) as H.
    rewrite external_size,(document_nodes D) in H. exact (trans H (le_n_S _ _ (physical_length _))).
  - intros l r E k. rewrite E in D,F.
    destruct (@Address.endpoints l r u D) as [X [Y _]]. split;[exact X|]. split;[exact Y|].
    split.
    + rewrite ordered_lookup,linear_flags,F,(prefix_cut l r).
      set (q:=fst (startAt l)) in *. set (tail:=physical (snd (startAt l)++r)).
      change (earliest m (length q) tail (hitAtOrAfter m (q++tail) 0 (0+length q))).
      rewrite skip_scope. apply earliest_correct.
    + apply plus_both;[apply plus_both;auto using row_cost,rank_cost|].
      eapply trans;[exact (total_cost u 0 k (Some k) eq_refl)|].
      pose proof (search_cost (number u 0) (Some k)) as K.
      now rewrite (proj1 (sizes u 0)) in K.
Qed.
Print Assumptions after_inputs.
Print Assumptions position_and_pair.
