(* Vertical rank and source offset are two readings of one in-order
   sequence. In the weight projection, the node label is the length
   without LF. No display positions, row ids, or glyphs enter this proof. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender NativeEdit Kernel Rendering Operations Selection Restriction
  StringEditor Rank FenceLookup RankProgram NativeRank Balance Bridge RowIntervals
  RetainedRows AddressProgram.
Set Implicit Arguments.
Definition widths t := map fst (order t).
Fixpoint measured (rows:list nat) :=
  match rows with []=>0 | n::rest=>S n+measured rest end.
Lemma combine xs ys : measured (xs++ys)=measured xs+measured ys.
Proof.
  induction xs as [|x xs IH];[reflexivity|].
  cbn [app measured]. now rewrite IH,assoc.
Qed.
Lemma order_width l n marker r :
  widths (Node l n marker r)=widths l++n::widths r.
Proof. unfold widths. cbn [order]. rewrite map_join. reflexivity. Qed.
Lemma cached t : measured (widths t)=mass t.
Proof.
  induction t as [|l L n flag r R];[reflexivity|].
  rewrite order_width,combine. cbn [measured mass]. now rewrite L,R,assoc.
Qed.
Lemma slots t : length (widths t)=nodes t.
Proof. unfold widths. now rewrite map_length,order_size. Qed.

(* Independent oracle: consume lengths from the first row to the end.
   The last accessible column of every line is the separator itself. *)
Fixpoint locate rows pos rank : option nat :=
  match rows with
  | []=>None
  | n::rest=>if Nat.leb pos n then Some rank else locate rest (pos-S n) (S rank)
  end.
Lemma next_le n p : Nat.ltb p (S n)=Nat.leb p n.
Proof. reflexivity. Qed.
Lemma take_left n p q : p<=n -> Nat.ltb p (S n+q)=true.
Proof. intro H. apply le_bool. exact (trans (le_n_S _ _ H) (plus_left _ _)). Qed.
Lemma past_head m n k :
  m<=n -> Nat.ltb n (m+k)=Nat.ltb (n-m) k.
Proof.
  revert n. induction m as [|m IH];intros [|n] L;try solve [inversion L|reflexivity].
  - exact (IH n (le_S_n _ _ L)).
Qed.
Lemma subtract_head a b c : a-(b+c)=(a-b)-c.
Proof.
  revert a. induction b as [|b IH];intros [|a];try reflexivity. exact (IH a).
Qed.
Lemma beyond n p : Nat.leb p n=false -> S n<=p.
Proof. revert p. induction n;intros [|p] H;try discriminate; apply le_n_S;auto using le_0_n. Qed.
Lemma locate_append xs : forall ys p base,
  locate (xs++ys) p base =
  if Nat.ltb p (measured xs) then locate xs p base
  else locate ys (p-measured xs) (base+length xs).
Proof.
  induction xs as [|x xs IH];intros ys p base.
  - cbn [app measured length]. now rewrite <-plus_n_O, minus_zero.
  - cbn [app measured locate length].
    destruct (Nat.leb p x) eqn:H.
    + apply le_bool in H. now rewrite (take_left _ H).
    + pose proof (beyond _ _ H) as L.
      rewrite (past_head (measured xs) L),subtract_head,<-plus_n_Sm. apply IH.
Qed.

Theorem offset_descent t : forall pos base,
  fst (byUnit t pos base)=locate (widths t) pos base.
Proof.
  induction t as [|l L n b r R];intros pos base;[reflexivity|].
  rewrite order_width,locate_append,cached,slots.
  cbn [byUnit locate]. destruct (Nat.ltb pos (mass l)).
  - rewrite <-L. now destruct (byUnit l pos base).
  - rewrite next_le. destruct (Nat.leb (pos-mass l) n);[reflexivity|].
    rewrite <-R. now destruct (byUnit r (pos-mass l-S n) (S (base+nodes l))).
Qed.
Lemma fwd a b : a<=b -> Nat.ltb a b=true \/ a=b.
Proof.
  intro L. inversion L;[now right|]. left. apply le_bool. now apply le_n_S.
Qed.
Lemma prefix xs : forall ys i, i<=length (xs:list nat) ->
   firstn i (xs++ys)=firstn i xs.
Proof.
  induction xs as [|x xs IH];intros ys [|i] H;try reflexivity.
  - inversion H.
  - cbn [app firstn]. f_equal. now apply IH,le_S_n.
Qed.
Lemma beyond_prefix (xs ys:list nat) i : firstn (length xs+i) (xs++ys)=xs++firstn i ys.
Proof.
  induction xs as [|x xs IH];[reflexivity|].
  cbn [app firstn Nat.add length]. now rewrite IH.
Qed.
Theorem rank_descent t : forall row base, row<nodes t ->
  fst (byRank t row base)=Some (base+measured (firstn row (widths t))).
Proof.
  induction t as [|l L n b r R];intros row base H;[inversion H|].
  rewrite order_width. cbn [byRank].
  destruct (Nat.eqb row (nodes l)) eqn:E.
  - apply eqb_true in E. rewrite E,<-slots,(proj1 (keep_rows _ _)),cached. reflexivity.
  - destruct (Nat.ltb row (nodes l)) eqn:C.
    + apply le_bool in C.
      assert (A:row<=length (widths l)) by (rewrite slots;exact (le_S_n _ _ (le_S _ _ C))).
      rewrite (prefix _ _ A),<-(L row base C). now destruct (byRank l row base).
    + apply less_true,le_bool in C.
      assert (D:S (nodes l)<=row).
      { inversion C;[subst;now rewrite self_equal in E|now apply le_n_S]. }
      rewrite size_step in H.
      pose proof (split_order _ _ (proj1 (le_bool _ _) D)) as P.
      set (j:=row-S (nodes l)) in *. rewrite plus_one.
      assert (B:j<nodes r).
      { rewrite <-P in H. unfold lt in H. rewrite plus_n_Sm in H.
        assert (drop:forall k x y,k+x<=k+y -> x<=y).
        { intro k. induction k;intros x y T;[exact T|apply IHk;now apply le_S_n]. }
        exact (drop (S (nodes l)) _ _ H). }
      assert (Z:forall i, S i+j=i+S j) by (intro i;exact (plus_n_Sm i j)).
      rewrite <-P,sub_plus,<-slots,Z,beyond_prefix,combine,cached.
      cbn [firstn measured]. rewrite (assoc (mass l)),(assoc base (mass l+S n)).
      rewrite <-(R j (base+(mass l+S n)) B). now destruct (byRank r j _).
Qed.

Definition rowUnits (rows:list Text) := map (@length nat) rows.
Lemma full_text s : measured (rowUnits (physical s))=S (length s).
Proof.
  induction s as [|x xs IH];[reflexivity|].
  rewrite physical_cons. unfold rowUnits,front in *.
  destruct (Nat.eqb x LF).
  - cbn [map length measured Nat.add]. now rewrite IH.
  - destruct (physical xs) as [|y ys] eqn:E; [exfalso;exact (nonempty E)|].
    cbn [map measured length Nat.add] in *. now rewrite IH.
Qed.
Lemma end_of_line (p:Text) :
  measured (rowUnits (fst (startAt p)))+length (snd (startAt p))=length p.
Proof.
  pose proof (full_text p) as H. pose proof (prefix_cut p []) as P.
  assert (Z:forall x:Text,x++[]=x) by (intro x;induction x;cbn;congruence).
  rewrite !Z, (just_one _ (prefix_plain p)) in P.
  unfold rowUnits in H|-*. rewrite P,map_join,combine in H.
  cbn [map measured length] in H. rewrite <-plus_n_O,<-plus_n_Sm in H. now injection H.
Qed.
Lemma partial_head p s : plain p=true ->
   headRow (split (p++s))=p++headRow (split s).
Proof.
  induction p as [|x xs IH];[reflexivity|].
  cbn [plain]. destruct (Nat.eqb x LF) eqn:E;try discriminate.
  intro T. change (headRow (prepend x (split (xs++s)))=x::(xs++headRow (split s))).
  unfold prepend. now rewrite E,IH.
Qed.
Lemma locate_start pre n post column : column<=n ->
  locate (pre++n::post) (measured pre+column) 0=Some (length pre).
Proof.
  intro H. rewrite locate_append,not_beyond_start,sub_plus.
  cbn [locate]. now rewrite (proj1 (le_bool _ _) H).
Qed.
Definition describes s t := widths t=rowUnits (physical s).
Lemma document_mass s t : describes s t -> mass t=S(length s).
Proof. unfold describes. intro H. now rewrite <-cached,H,full_text. Qed.
Lemma document_nodes s t : describes s t -> nodes t=length (physical s).
Proof. unfold describes,rowUnits. intro H. now rewrite <-slots,H,map_length. Qed.
Theorem endpoints l r t : describes (l++r) t ->
  let row:=length (fst (startAt l)) in
  let column:=length (snd (startAt l)) in
  rowAt t (Some (length l))=Some row /\
  position t (Some row)=Some (length l-column) /\ column<=length l.
Proof.
  intro H. cbn zeta.
  pose proof (document_mass H) as M. pose proof (document_nodes H) as N.
  unfold describes in H. rewrite prefix_cut in N,H.
  set (p:=fst (startAt l)) in *. set (x:=snd (startAt l)) in *.
  pose proof (end_of_line l) as E. fold p x in E.
  rewrite length_app in N. unfold physical in N. cbn [length] in N.
  assert (L:length p<nodes t).
  { rewrite N,<-plus_n_Sm. apply le_n_S,plus_left. }
  unfold rowUnits,physical in H. rewrite map_join in H.
  assert (G:mass t-1=length l+length r).
  { rewrite M,length_app. destruct (length l+length r);reflexivity. }
  assert (Q: length (map (@length nat) p)=length p) by apply map_length.
  split.
  - unfold rowAt. rewrite G,not_beyond_start,offset_descent,H.
    cbn [map]. rewrite <-E. unfold rowUnits. rewrite <-Q.
    apply locate_start. rewrite partial_head;[rewrite length_app;apply plus_left|apply prefix_plain].
  - split.
    + unfold position. rewrite (less_false _ _ (proj1 (le_bool _ _) (le_S_n _ _ (le_S _ _ L)))).
      destruct (Nat.eqb (length p) (nodes t)) eqn:A.
      * apply eqb_true in A. rewrite A in L. exfalso. exact (no_cycle L).
      * rewrite (rank_descent t 0 L),H,<-E,cancel_end.
        rewrite <-Q,(proj1 (keep_rows _ _)). reflexivity.
    + rewrite <-E,comm. apply plus_left.
Qed.
Print Assumptions endpoints.

Lemma rank_cost t : forall i base, snd (byRank t i base)<=levels t.
Proof.
  induction t as [|l L n flag r R];intros i base;[constructor|].
  cbn [levels byRank].
  destruct (Nat.eqb _ _);[apply le_n_S,le_0_n|].
  destruct (Nat.ltb _ _).
  - specialize (L i base). destruct (byRank l i base).
    exact (le_n_S _ _ (trans L (max_l _ _))).
  - specialize (R (i-(nodes l+1)) (base+(mass l+S n))).
    destruct (byRank r _ _). exact (le_n_S _ _ (trans R (max_r _ _))).
Qed.
Lemma row_cost t : forall pos rank, snd (byUnit t pos rank)<=levels t.
Proof.
  induction t as [|l L n flag r R];intros i base;[constructor|].
  cbn [levels byUnit]. destruct (Nat.ltb i (mass l)).
  - specialize (L i base). destruct (byUnit l i base).
    exact (le_n_S _ _ (trans L (max_l _ _))).
  - destruct (Nat.ltb _ _);[apply le_n_S,le_0_n|].
    specialize (R (i-mass l-S n) (S (base+nodes l))).
    destruct (byUnit r _ _). exact (le_n_S _ _ (trans R (max_r _ _))).
Qed.

(* Each cut of replace() uses two calls in each direction. The length
   of the inserted text and the lengths of both edge rows never enter
   this search bound. *)
Theorem both_edges l old r t :
  describes (l++old++r) t -> balanced t ->
  let a:=length l in let b:=length (l++old) in
  let i:=length (fst (startAt l)) in let j:=length (fst (startAt (l++old))) in
  rowAt t (Some a)=Some i /\ rowAt t (Some b)=Some j /\
  position t (Some i)=Some (a-length (snd (startAt l))) /\
  position t (Some j)=Some (b-length (snd (startAt (l++old)))) /\
  floorBound (levels t)<=S(S(length (l++old++r))) /\
  snd (byUnit t a 0)+snd (byUnit t b 0)+snd (byRank t i 0)+snd (byRank t j 0)
    <=levels t+levels t+levels t+levels t.
Proof.
  intros I B. cbn zeta.
  destruct (@endpoints l (old++r) t I) as [A [P _]].
  assert (U: describes ((l++old)++r) t) by (now rewrite <- app_assoc).
  destruct (@endpoints (l++old) r t U) as [C [Q _]].
  split;[exact A|]. split;[exact C|]. split;[exact P|]. split;[exact Q|].
  split.
  - pose proof (height_bound (full_height _ B)) as H.
    rewrite external_size,(document_nodes I) in H.
    exact (trans H (le_n_S _ _ (physical_length _))).
  - repeat apply plus_both;auto using rank_cost,row_cost.
Qed.
Theorem invalid_position s t n :
  describes s t -> length s<n -> rowAt t (Some n)=None.
Proof.
  intros A B. unfold rowAt. rewrite (document_mass A).
  replace (S (length s)-1) with (length s) by (now destruct (length s)).
  unfold Nat.ltb. now rewrite (proj1 (le_bool _ _) B).
Qed.
Theorem terminal s t : describes s t ->
  position t (Some (nodes t))=Some (length s).
Proof.
  intro A. unfold position. rewrite never_self,self_equal,(document_mass A).
  now destruct (length s).
Qed.
Print Assumptions both_edges.
Print Assumptions invalid_position.
Print Assumptions terminal.
