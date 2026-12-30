(* A retained row is a concrete occurrence outside the changed rank
   interval. Content equality with a neighbour is never a retention test. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit NativeRank RowIntervals Edges.
Set Implicit Arguments.
Definition empty (t:Text) := match t with []=>true | _=>false end.
Definition starts (t:Text) := match t with []=>false | x::_=>Nat.eqb x LF end.
Fixpoint ends (t:Text) :=
  match t with []=>false | x::xs=>if empty xs then Nat.eqb x LF else ends xs end.
Fixpoint plain (t:Text) :=
  match t with []=>true | x::xs=>if Nat.eqb x LF then false else plain xs end.
Lemma prefix_plain s : plain (snd (startAt s))=true.
Proof.
  induction s as [|x s IH]; [reflexivity|].
  cbn [startAt]. destruct (startAt s) as [e last]. cbn [snd] in IH.
  destruct (Nat.eqb x LF) eqn:E;[exact IH|]. destruct e;[|exact IH].
  cbn [snd plain]. now rewrite E.
Qed.
Lemma suffix_plain s : plain (headRow (split s))=true.
Proof.
  induction s as [|x s IH]; [reflexivity|].
  change (plain (headRow (prepend x (split s)))=true).
  unfold prepend. destruct (Nat.eqb x LF) eqn:E;[reflexivity|].
  cbn [headRow plain]. now rewrite E.
Qed.
Lemma just_one s : plain s=true -> physical s=[s].
Proof.
  induction s as [|x s IH];[reflexivity|]. cbn [plain].
  destruct (Nat.eqb x LF) eqn:E;[discriminate|].
  intro H. rewrite physical_cons,(IH H). unfold front. now rewrite E.
Qed.
Lemma line_break s tail : plain s=true ->
  physical (s++LF::tail) = s::physical tail.
Proof.
  induction s as [|x s IH].
  - cbn [app]. rewrite physical_cons. reflexivity.
  - cbn [plain app]. destruct (Nat.eqb x LF) eqn:E; [discriminate|].
    intro H. rewrite physical_cons,(IH H). unfold front. now rewrite E.
Qed.
Lemma last_break s t : plain t=true ->
  physical (s++LF::t) = physical s ++ [t].
Proof.
  intro H. rewrite suffix_cut. unfold split at 1 2.
  change (physical (s++[]) ++ (headRow (split t)::tailRows (split t)) = physical s ++ [t]).
  assert (B:s++[]=s) by (clear;induction s;cbn [app];auto;now f_equal).
  rewrite B. exact (f_equal (fun x=>physical s++x) (just_one t H)).
Qed.
Lemma split_last t : ends t=true -> exists xs,t=xs++[LF].
Proof.
  induction t as [|x xs IH]; [discriminate|].
  cbn [ends].
  destruct xs as [|y ys].
  - intro E. apply eqb_true in E. exists []. now rewrite E.
  - intro E. destruct (IH E) as [p H]. exists (x::p). now rewrite H.
Qed.
Lemma full_prefix (x:Text) : firstn (length x) x=x.
Proof. induction x;cbn [length firstn];auto;now f_equal. Qed.
Lemma strip_last (x:Text) : firstn (length (x++[LF])-1) (x++[LF])=x.
Proof.
  rewrite length_app. cbn [length].
  rewrite <-plus_one, StringEditor.comm, sub_plus. apply keep_prefix.
Qed.

Definition begins v r := orb (starts v) (andb (empty v) (empty r)).
Definition finishes l v := orb (ends v) (andb (empty v) (empty l)).
Definition allowedEdges l v r (a z:bool) :=
  (a=true -> begins v r=true) /\ (z=true -> finishes l v=true) /\
  (a=true -> z=true -> empty v=false).
Definition edges l d r v :=
  retainedEdges (negb (empty l)) (negb (finishes l d)) (begins d r)
                (empty r) (negb (plain d)) (empty v) (starts v) (ends v).
Lemma yes_and x y : andb x y=true -> x=true /\ y=true.
Proof. destruct x,y;simpl;intuition discriminate. Qed.
Lemma double_not x : negb (negb x)=x. Proof. now destruct x. Qed.
Lemma decoded_edges l d r v :
  let '(a,z):=edges l d r v in
  allowedEdges l d r a z /\ allowedEdges l v r a z.
Proof.
  unfold edges,retainedEdges.
  rewrite (double_not (empty l)),(double_not (finishes l d)).
  replace (andb (empty l) (empty v)) with (andb (empty v) (empty l)) by
    (destruct (empty l),(empty v);reflexivity).
  fold (finishes l v) (begins v r).
  set (z:=andb (finishes l d) (finishes l v)).
  set (a:=andb (andb (begins d r) (begins v r)) (orb (negb z) (andb (negb (plain d)) (negb (empty v))))).
  assert (X:a=true -> begins d r=true /\ begins v r=true).
  { intro H. apply yes_and in H. exact (yes_and _ _ (proj1 H)). }
  assert (Z:z=true -> finishes l d=true /\ finishes l v=true) by apply yes_and.
  assert (B:a=true -> z=true -> empty d=false /\ empty v=false).
  { intros A H. unfold a in A. rewrite H in A. apply yes_and in A.
    destruct A as [_ Y]. cbn [negb orb] in Y. apply yes_and in Y.
    destruct Y as [P Q]. destruct d;[discriminate|]. split;[reflexivity|].
    now destruct (empty v). }
  unfold allowedEdges. split;split;intuition.
Qed.
Definition kept (a:bool) (x:Text) := if a then [x] else [].
Lemma minus_zero n : n-0=n.
Proof. destruct n;reflexivity. Qed.
Theorem assemble_exact l v r a z :
  plain l=true -> plain r=true -> allowedEdges l v r a z ->
  physical (l++v++r)=kept a l++assembledRows l v r a z++kept z r.
Proof.
  intros L R [A [Z B]].
  assert (tail:forall xs:list Text, xs++[]=xs).
  { clear;induction xs;cbn [app];auto;now f_equal. }
  destruct a,z.
  - destruct v as [|x v];[discriminate (B eq_refl eq_refl)|].
    specialize (A eq_refl). change (orb (Nat.eqb x LF) false=true) in A.
    destruct (Nat.eqb x LF) eqn:E;[|discriminate]. apply eqb_true in E. subst x.
    change (physical (l++LF::(v++r))=l::(assembledRows l (LF::v) r true true++[r])).
    rewrite line_break;[|assumption].
    destruct v as [|y ys];[cbn [app]; rewrite (just_one _ R);reflexivity|].
    specialize (Z eq_refl). change (orb (ends (y::ys)) false=true) in Z.
    assert (H:ends (y::ys)=true) by now destruct (ends (y::ys)).
    destruct (split_last _ H) as [xs V]. rewrite V,<-app_assoc. cbn [app]. rewrite last_break;[|assumption].
    unfold assembledRows. cbn [asCount length skipn]. rewrite length_app.
    cbn [length]. rewrite (plus_one (length xs)).
    cbn [Nat.leb Nat.add Nat.sub].
    rewrite !minus_zero,keep_prefix.
    assert (T:xs++[]=xs) by (clear;induction xs;cbn [app];auto;now f_equal).
    now rewrite T.
  - specialize (A eq_refl).
    destruct v as [|x v].
    + destruct r;[|discriminate]. cbn [app]. assert (T:l++[]=l) by (clear;induction l;cbn [app];auto;now f_equal). rewrite T,(just_one _ L). reflexivity.
    + change (orb (Nat.eqb x LF) false=true) in A.
      destruct (Nat.eqb x LF) eqn:E;[|discriminate]. apply eqb_true in E. subst x.
      cbn [app]. rewrite line_break;[|assumption].
      unfold assembledRows,kept. cbn [asCount length Nat.add Nat.leb Nat.sub skipn app].
      rewrite !minus_zero,full_prefix,tail. reflexivity.
  - specialize (Z eq_refl).
    destruct v as [|x v].
    + destruct l;[|discriminate]. cbn [app]. rewrite (just_one _ R). reflexivity.
    + assert (H:ends (x::v)=true).
      { unfold finishes in Z. destruct (ends (x::v)); [reflexivity|discriminate]. }
      destruct (split_last _ H) as [xs V]. rewrite V,<-app_assoc. cbn [app].
      rewrite (app_assoc l xs),last_break;[|assumption].
      unfold assembledRows,kept. cbn [asCount Nat.add skipn]. rewrite minus_zero,strip_last.
      rewrite length_app. cbn [length]. rewrite plus_one.
      assert (T:xs++[]=xs) by (clear;induction xs;cbn [app];auto;now f_equal).
      rewrite T. reflexivity.
  - unfold assembledRows,kept. cbn [asCount Nat.add Nat.leb skipn app].
    rewrite !minus_zero,full_prefix,tail. reflexivity.
Qed.
Print Assumptions decoded_edges.
Print Assumptions assemble_exact.

(* The fast path modifies one preclassified row without changing tree
   shape. Its result has the same flags as the full cut-and-join path. *)
Require Import Rendering Rank FenceLookup RankProgram Balance Bridge Partitions BuildTree RankSplice.
Fixpoint writeItem {A:Type} (xs:list A) i (b:A) :=
  match xs,i with
  | [],_ => []
  | _::rest,0=>b::rest
  | h::rest,S j=>h::writeItem rest j b
  end.
Lemma write_beyond {A:Type} (xs:list A) b : forall i, length xs <= i -> writeItem xs i b=xs.
Proof.
  induction xs as [|x xs IH]; intros [|i] K; try reflexivity;[inversion K|].
  cbn [writeItem]. now rewrite IH by exact (le_S_n _ _ K).
Qed.
Lemma write_before {A:Type} (xs:list A) x r b : forall i, i<length xs ->
  writeItem (xs++x::r) i b=writeItem xs i b++x::r.
Proof.
  induction xs as [|a xs IH];intros [|i] K;try solve [reflexivity|inversion K].
  cbn [app writeItem]. rewrite IH;[reflexivity|exact (le_S_n _ _ K)].
Qed.
Lemma write_here {A:Type} (xs:list A) x r b :
  writeItem (xs++x::r) (length xs) b=xs++b::r.
Proof. induction xs;cbn [app length writeItem];[reflexivity|now rewrite IHxs]. Qed.
Lemma write_later {A:Type} (xs:list A) x r b j :
  writeItem (xs++x::r) (S (length xs)+j) b=xs++x::writeItem r j b.
Proof. induction xs;cbn [app length writeItem Nat.add];[reflexivity|f_equal;exact IHxs]. Qed.
Lemma flags_of_node l i b r :
  flags (Node l i b r)=flags l++b::flags r.
Proof. unfold flags. cbn [order]. now rewrite map_join. Qed.
Theorem modify_flags t b : forall i,
  flags (nativeModify t i b)=writeItem (flags t) i b.
Proof.
  induction t as [|l L j p r R];intro i;[now destruct i|].
  cbn [nativeModify]. destruct (Nat.leb (nodes _) i) eqn:Z.
  - symmetry. apply write_beyond. rewrite flag_count. now apply le_bool.
  - rewrite flags_of_node. destruct (Nat.eqb i (nodes l)) eqn:E.
    + apply eqb_true in E. rewrite flags_of_node,E,<-flag_count. symmetry. apply write_here.
    + destruct (Nat.ltb i (nodes l)) eqn:H.
      * rewrite flags_of_node,L,write_before;[reflexivity|].
        rewrite flag_count. now apply le_bool.
      * destruct (forward_index i (nodes l) E H) as [d D].
        rewrite flags_of_node,R,D.
        replace (S (nodes l)+d-nodes l-1) with d.
        2: { change (d=S (nodes l+d)-nodes l-1). rewrite plus_n_Sm,sub_plus. destruct d;reflexivity. }
        rewrite <-(flag_count l),write_later. reflexivity.
Qed.
Print Assumptions modify_flags.

Require Import Restriction TreeProgram.
Definition changeRows limit t start removed (fresh:list bool) :=
  match removed,fresh with
  | 1,b::[] => Some (nativeModify t start b)
  | _,_ =>
    match buildList fresh with
    | None=>None
    | Some incoming =>
      match nativeSplice limit t (Some start) (Some removed) incoming with
      | Some (out,_,_)=>Some out
      | None=>None
      end
    end
  end.
Lemma update_exact limit t pre old fresh post :
  balanced t -> flags t=pre++old++post ->
  length (pre++old++post)<=limit -> length (pre++fresh++post)<=limit ->
  exists result,
    changeRows limit t (length pre) (length old) fresh=Some result /\
    balanced result /\ flags result=pre++fresh++post.
Proof.
  intros B F O N.
  destruct (@list_update t _ _ _ _ limit B F O N)
    as [incoming [out [d [k [G [P [T [Y _]]]]]]]].
  assert (general:exists result,
    (match buildList fresh with
    | None=>None
    | Some tree=>
      match nativeSplice limit t (Some (length pre)) (Some (length old)) tree with
      | Some (u,_,_)=>Some u | None=>None end end)=Some result /\
    balanced result /\ flags result=pre++fresh++post).
  { exists out. rewrite G,P. auto. }
  destruct old as [|x [|y old]],fresh as [|b [|v fresh]];try exact general.
  exists (nativeModify t (length pre) b). split;[reflexivity|].
  split;[exact ((proj2 (proj2 (proj2 (modify_shape t b _)))) B)|].
  rewrite modify_flags,F. cbn [app]. apply write_here.
Qed.

(* The flags translate typed endpoint facts. keepFirst and keepLast
   determine both which existing rows remain and which inserted LFs are
   excluded from the input to buildRange. *)
Definition applyRows {A T:Type} (applyChange:nat->T->nat->nat->list A->option T)
    (pred:Text->A) limit t l old v r :=
  let a:=snd (startAt l) in let b:=headRow (split r) in
  let '(first,last):=edges a old b v in
  applyChange limit t (length (fst (startAt l))+asCount first)
    (length (affected old l r)-asCount first-asCount last)
    (map pred (assembledRows a v b first last)).
Definition retainedIndex := applyRows changeRows.
Lemma length_kept a t : length (kept a t)=asCount a.
Proof. now destruct a. Qed.
Lemma removed_length l mid r a z :
  length (kept a l++mid++kept z r)-asCount a-asCount z=length mid.
Proof. now rewrite !length_app,!length_kept, sub_plus,cancel_end. Qed.
Lemma combine_rows (p x y z s:list Text) :
  p++(x++y++z)++s=(p++x)++y++(z++s).
Proof. now rewrite <- !app_assoc. Qed.
(* Lengths and marker eligibility are observations of the same edit.
   Parameterize the proof over the stored value, keeping one definition
   of the physical cuts and the insertion program. *)
Theorem preserve_rows {A Representation:Type} (invariant:Representation->Prop) (contents:Representation->list A)
    (applyChange:nat->Representation->nat->nat->list A->option Representation)
    (pred:Text->A) limit t l old v r :
  (forall pre removed fresh post,
    invariant t -> contents t=pre++removed++post ->
    length (pre++removed++post)<=limit -> length (pre++fresh++post)<=limit ->
    exists result,applyChange limit t (length pre) (length removed) fresh=Some result /\
       invariant result /\ contents result=pre++fresh++post) ->
  (invariant t /\ contents t=map pred (physical (l++old++r))) ->
  S (length (l++old++r))<=limit -> S (length (l++v++r))<=limit ->
  exists result,applyRows applyChange pred limit t l old v r=Some result /\
      (invariant result /\ contents result=map pred (physical (l++v++r))).
Proof.
  intros local [B O] M N. pose proof (trans (physical_length _) M) as L.
  pose proof (trans (physical_length _) N) as R.
  unfold applyRows. pose proof (decoded_edges (snd (startAt l)) old (headRow (split r)) v) as E.
  destruct (edges _ _ _ _) as [a z]. destruct E as [X Y].
  assert (P : affected old l r=kept a (snd (startAt l)) ++
    assembledRows (snd (startAt l)) old (headRow (split r)) a z ++ kept z (headRow (split r))).
  { apply assemble_exact;auto using prefix_plain,suffix_plain. }
  assert (Q : affected v l r=kept a (snd (startAt l)) ++
    assembledRows (snd (startAt l)) v (headRow (split r)) a z ++ kept z (headRow (split r))).
  { apply assemble_exact;auto using prefix_plain,suffix_plain. }
  rewrite exactly_local,P,combine_rows,!map_join in O.
  rewrite exactly_local,P,combine_rows in L. rewrite exactly_local,Q,combine_rows in R.
  assert (U:forall x y z, length (x++y++z)<=limit ->
      length (map pred x++map pred y++map pred z)<=limit).
  { intros p q s H. now rewrite <- !map_join,map_length. }
  pose proof (U _ _ _ L) as P0. pose proof (U _ _ _ R) as D.
  rewrite !map_join in P0. rewrite !map_join in D.
  destruct (local _ _ _ _ B O P0 D) as [out [I [T F]]].
  exists out. split.
  - rewrite P,removed_length. rewrite !length_app,!map_length,length_kept in I. exact I.
  - split;[exact T|]. now rewrite exactly_local,Q,combine_rows,!map_join.
Qed.
Theorem retained_update pred limit t l old v r :
  indexes pred (l++old++r) t ->
  S (length (l++old++r))<=limit -> S (length (l++v++r))<=limit ->
  exists result, retainedIndex pred limit t l old v r=Some result /\
                indexes pred (l++v++r) result.
Proof.
  apply (@preserve_rows bool Tree balanced flags changeRows pred limit t l old v r).
  intros. now apply update_exact.
Qed.
Print Assumptions retained_update.
