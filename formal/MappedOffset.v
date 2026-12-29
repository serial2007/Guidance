(* From arbitrary caller positions through the concrete source mapping.
   Coordinates are signed on entry. None denotes a negative integer. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Operations Rendering StringEditor NativeEdit
  Selection Restriction Rank Balance LiteralSpan OffsetProgram.
Set Implicit Arguments.
Lemma scan_from xs i n a : forall j,
  nativeScan xs i n a j = scanOffsets xs (i+j) n (a+j).
Proof.
  induction n;intro j; [reflexivity|].
  cbn [nativeScan scanOffsets]. rewrite IHn,<- !plus_n_Sm.
  now destruct (atSource _ _ _).
Qed.
Definition admitted xs limit v r i n (strict:bool) :=
  if Nat.eqb v 0 then None else
  if Nat.ltb limit v then None else if Nat.ltb limit r then None else
  match nativeStart xs v r i with
  | Some a => if literalRun xs v r i n a strict then Some a else None
  | None=>None
  end.
Lemma gates xs v r i n a (strict:bool) :
  Nat.eqb (length xs) v=true -> permits 0 v i n=true ->
  (if permits 0 r a n then
     if nativeScan xs i n a 0 then
       if strict then
         if match i with
            | 0=>true
            | S p=>if Nat.eqb a 0 then false else atSource xs p (a-1)
            end then
           if Nat.ltb (i+n) v then
             if atSource xs (i+n) (a+n) then Some a else None
           else Some a
         else None
       else Some a
     else None
   else None) = if literalRun xs v r i n a strict then Some a else None.
Proof.
  intros X R. unfold literalRun,neighbours. rewrite X,R,scan_from,<- !plus_n_O.
  rewrite (eqb_true _ _ X).
  cbn [andb]. destruct (permits 0 r a n);[|reflexivity].
  destruct (scanOffsets xs i n a);[|reflexivity].
  destruct strict;[|reflexivity].
  destruct i as [|i],a as [|a];cbn [negb orb andb Nat.eqb];
    try replace (S a-1) with a by (destruct a;reflexivity);
    try destruct (atSource xs i a);try reflexivity;
    now destruct (Nat.ltb _ _).
Qed.
Theorem refine_offset xs limit v r i n strict :
  nativeLiteral xs limit (Some v) (Some r) (Some i) (Some n) strict =
  admitted xs limit v r i n strict.
Proof.
  unfold nativeLiteral,admitted.
  destruct (Nat.eqb v 0),(Nat.ltb limit v),(Nat.ltb limit r);try reflexivity.
  destruct (Nat.eqb (length xs) v) eqn:X.
  - destruct (permits 0 v i n) eqn:P.
    + destruct (nativeStart _ _ _ _);[now apply gates|reflexivity].
    + destruct (nativeStart _ _ _ _);[unfold literalRun;now rewrite P,X|reflexivity].
  - destruct (nativeStart _ _ _ _);[unfold literalRun;now rewrite X|reflexivity].
Qed.

Definition validOrigin xs v r i a :=
  (i=v /\ exists last, readOffset xs (i-1)=Some last /\ last<r /\ a=S last) \/
  (i<>v /\ readOffset xs i=Some a).
Theorem origin_ok xs v r i a :
  nativeStart xs v r i=Some a <-> validOrigin xs v r i a.
Proof.
  unfold nativeStart,validOrigin. destruct (Nat.eqb i v) eqn:E.
  - apply eqb_true in E. subst v. split.
    + destruct (readOffset xs (i-1)) as [l|] eqn:H;[|discriminate].
      destruct (Nat.ltb l r) eqn:B;[|discriminate].
      intro K. injection K as K. left. split;[reflexivity|].
      exists l. split;[reflexivity|]. split;[now apply le_bool|auto].
    + intros [[_ [l [R [L A]]]]|[C _]];[|contradiction].
      rewrite R,A. unfold Nat.ltb. now rewrite (proj1 (le_bool _ _) L).
  - assert (D:i<>v) by (intro H;subst;now rewrite self_equal in E).
    split;[auto|]. intros [[K _]|[_ K]];[contradiction|assumption].
Qed.
Theorem complete_offset xs limit v r i n strict a :
  nativeLiteral xs limit (Some v) (Some r) (Some i) (Some n) strict=Some a <->
    v<>0 /\ v<=limit /\ r<=limit /\ validOrigin xs v r i a /\
    length xs=v /\ i<=v /\ n<=v-i /\ a<=r /\ n<=r-a /\
    aligned xs i n a /\ (strict=true -> neighbours xs i n a=true).
Proof.
  rewrite refine_offset. unfold admitted. split.
  - destruct (Nat.eqb v 0) eqn:E,(Nat.ltb limit v) eqn:V,(Nat.ltb limit r) eqn:R;
      try discriminate.
    destruct (nativeStart xs v r i) as [p|] eqn:S;[|discriminate].
    destruct (literalRun _ _ _ _ _ _ _) eqn:G;[|discriminate].
    intro A. injection A as A. subst p. split;[intro K;subst;discriminate|].
    split;[apply le_bool;now apply less_true|]. split;[apply le_bool;now apply less_true|].
    split;[now apply origin_ok|now apply literal_iff].
  - intros [E [V [R [S P]]]].
    rewrite (less_false _ _ (proj1 (le_bool _ _) V)),(less_false _ _ (proj1 (le_bool _ _) R)),
      (proj2 (origin_ok _ _ _ _ _) S), (proj2 (literal_iff _ _ _ _ _ _ _) P).
    now destruct v.
Qed.
Theorem safe_offset xs limit v r i n strict a :
  nativeLiteral xs limit (Some v) (Some r) (Some i) (Some n) strict=Some a ->
  i+n<=limit /\ a+n<=limit /\
  (forall j, j<n -> readOffset xs (i+j)=Some (a+j)).
Proof.
  intro H. apply complete_offset in H. destruct H as [_ [U [R [_ K]]]].
  pose proof (proj2 (literal_iff _ _ _ _ _ _ _) K) as V.
  destruct (@no_overflow _ _ _ _ _ _ _ _ U R V) as [A B]. split;[assumption|].
  split;[assumption|]. tauto.
Qed.
Print Assumptions complete_offset.
Print Assumptions safe_offset.
