(* Physical input is an arbitrary UTF-16 string. Treat CRLF, CR and
   LF as one logical line break each, preserving the original spelling
   of every retained unit. Neither Unicode line separators nor NUL are
   paragraph terminators at the file boundary. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Rendering StringEditor NativeEdit
  Restriction Rank Balance.
Set Implicit Arguments.
Require Import WireProgram.
Definition pair x y := andb (Nat.eqb x CR) (Nat.eqb y LF).
Definition logical x := if Nat.eqb x CR then LF else x.
Fixpoint normalized (s:Text) : Text :=
  match s with
  | []=>[]
  | x::rest =>
    match rest with
    | []=>[logical x]
    | y::tail => if pair x y then LF::normalized tail else logical x::normalized rest
    end
  end.
Theorem logical_join left : forall right,
  normalized (concatenate left right) = normalized left++normalized right.
Proof.
  revert left. fix IH 1. intros [|x ys] right;[reflexivity|].
  pose proof (IH ys right) as One. destruct ys as [|y tail].
  - destruct right as [|z rest];[unfold concatenate,seam;now destruct (lastCr [x])|].
    unfold concatenate,seam. change (normalized (x::(if pair x z then [LF] else [])++z::rest)
                    =logical x::normalized (z::rest)).
    destruct (pair x z) eqn:P.
    + unfold pair in P. destruct (Nat.eqb x CR) eqn:C; [|discriminate].
      apply eqb_true in C. subst x. reflexivity.
    + change ((if pair x z then LF::normalized rest else logical x::normalized (z::rest))=logical x::normalized (z::rest)).
      now rewrite P.
  - unfold concatenate,seam.
    change (normalized (x::y::(tail++(if andb (lastCr (y::tail)) (startsLf right)
           then [LF] else [])++right))=normalized (x::y::tail)++normalized right).
    cbn [normalized]. destruct (pair x y) eqn:P.
    + pose proof (IH tail right) as Two. destruct tail as [|z rest].
      * unfold pair in P. destruct (Nat.eqb x CR);[|discriminate]. cbn [andb] in P. apply eqb_true in P. subst. reflexivity.
      * exact (f_equal (cons LF) Two).
    + exact (f_equal (cons (logical x)) One).
Qed.
Print Assumptions logical_join.

(* At physical end there is no additional implicit unit. On any other
   step the range consumes one code unit or a complete CRLF. *)
Lemma first_spelling x s :
  let '(one,rest):=consume (x::s) in
  one++rest=x::s /\ normalized one=[logical x] /\
  normalized (x::s)=logical x::normalized rest /\
  andb (lastCr one) (startsLf rest)=false.
Proof.
  destruct s as [|y tail].
  - cbn [consume startsLf]. destruct (Nat.eqb x CR) eqn:X;cbn [andb];
      repeat split;cbn [lastCr];now rewrite X.
  - change (let '(one,rest):=(if pair x y then ([CR]++[LF],tail) else ([x],y::tail)) in
       one++rest=x::y::tail /\ normalized one=[logical x] /\
       normalized (x::y::tail)=logical x::normalized rest /\
       andb (lastCr one) (startsLf rest)=false).
    destruct (pair x y) eqn:P.
    + unfold pair in P. destruct (Nat.eqb x CR) eqn:X;[|discriminate].
      cbn [andb] in P. apply eqb_true in X,P. subst. repeat split.
    + cbn [normalized]. rewrite P. repeat split. exact P.
Qed.

Fixpoint advance raw n : Text*Text :=
  match n,raw with
  | 0,_=>([],raw)
  | _,[]=>([],[])
  | S k,_ =>
     let '(one,rest):=consume raw in
     let '(kept,tail):=advance rest k in
     (one++kept,tail)
  end.
Lemma raw_cut n : forall raw,
  fst (advance raw n)++snd (advance raw n)=raw.
Proof.
  induction n as [|n IH];intros [|x xs];try reflexivity.
  pose proof (first_spelling x xs) as K.
  cbn [advance].
  destruct (consume (x::xs)) as [one rest]. specialize (IH rest).
  destruct (advance rest n) as [prefix suffix]. cbn [fst snd] in IH.
  cbn [fst snd]. rewrite <-app_assoc,IH. exact (proj1 K).
Qed.
Lemma has_first n raw :
  startsLf (fst (advance raw n))=true -> startsLf raw=true.
Proof.
  destruct n as [|n];[discriminate|]. destruct raw as [|y t];[discriminate|].
  cbn [advance consume]. destruct (andb _ _);destruct (advance _ n);[discriminate|auto].
Qed.

Theorem advance_exact n : forall raw,
  normalized (fst (advance raw n))=firstn n (normalized raw) /\
  normalized (snd (advance raw n))=skipn n (normalized raw).
Proof.
  induction n as [|n IH];intros [|x xs];try (now split).
  pose proof (first_spelling x xs) as K. cbn [advance].
  destruct (consume (x::xs)) as [one rest]. destruct K as [_ [H [A N]]].
  specialize (IH rest). pose proof (has_first n rest) as G.
  destruct (advance rest n) as [left right].
  cbn [fst snd] in IH,G|-*. destruct IH as [L R].
  assert (S:seam one left=[]).
  { unfold seam. destruct (lastCr one), (startsLf left);try reflexivity.
    now rewrite (G eq_refl) in N. }
  pose proof (logical_join one left) as J. unfold concatenate in J.
  rewrite S,H,L in J. cbn [app] in J. rewrite A,J,R. now split.
Qed.
Fixpoint localLF (s:Text) :=
  match s with []=>true | x::xs=>if Nat.eqb x CR then false else localLF xs end.
Lemma literal x tail :
  Nat.eqb x CR=false -> normalized (x::tail)=x::normalized tail.
Proof.
  intro E. destruct tail as [|y rest];cbn [normalized];unfold logical;rewrite E;[reflexivity|].
  unfold pair. now rewrite E.
Qed.
Lemma normalized_identity s : localLF s=true -> normalized s=s.
Proof.
  induction s as [|x xs IH];[reflexivity|].
  cbn [localLF]. destruct (Nat.eqb _ _) eqn:H;[discriminate|].
  intro L. now rewrite (literal _ _ H), (IH L).
Qed.
Lemma encode_exact windows s :
  localLF s=true -> normalized (encodeBreaks windows s)=s.
Proof.
  induction s as [|x xs IH];[reflexivity|].
  cbn [localLF]. destruct (Nat.eqb x CR) eqn:H;[discriminate|]. intro L.
  change (normalized ((if andb windows (Nat.eqb x LF) then CR::[LF] else [x]) ++
                      encodeBreaks windows xs)=x::xs).
  destruct windows, (Nat.eqb x LF) eqn:E;cbn [andb app];try now rewrite (literal _ _ H), (IH L).
  apply eqb_true in E. subst x. exact (f_equal (cons LF) (IH L)).
Qed.

(* Both the tree visitor and change visitor supply an ordered stream
   of unchanged raw slices and newly authored logical units. *)
Inductive Piece := Kept (raw:Text) | Written (logical:Text).
Definition physicalPiece crlf p := match p with
  | Kept raw => raw | Written s=>encodeBreaks crlf s end.
Definition meaning p := match p with
  | Kept raw=>normalized raw | Written s=>s end.
Fixpoint correctPieces pieces : Prop :=
  match pieces with []=>True | Kept _::rest=>correctPieces rest
  | Written s::rest=>localLF s=true /\ correctPieces rest end.
Fixpoint assemble crlf out pieces :=
  match pieces with []=>out
  | p::rest=>assemble crlf (concatenate out (physicalPiece crlf p)) rest end.
Theorem assemble_exact crlf pieces :
  correctPieces pieces -> forall out,
    normalized (assemble crlf out pieces)=normalized out++flat_map meaning pieces.
Proof.
  induction pieces as [|[raw|s] rest IH];intros H out.
  - cbn [assemble flat_map]. clear. induction (normalized out);cbn [app];auto;now f_equal.
  - cbn [assemble flat_map physicalPiece meaning].
    rewrite (IH H),logical_join,<-app_assoc. reflexivity.
  - destruct H as [L R]. cbn [assemble flat_map physicalPiece meaning].
    rewrite (IH R),logical_join,(encode_exact _ _ L),<-app_assoc. reflexivity.
Qed.
Print Assumptions advance_exact.
Print Assumptions assemble_exact.

Fixpoint route raw p :=
  match p with
  | Tail _=>[Kept raw]
  | Change k d v more=>
    let '(kept,r):=advance raw (length k) in
    let afterDelete:=snd (advance r (length d)) in
    Kept kept::Written v::route afterDelete more
  end.
Fixpoint authorizedLF p : Prop :=
  match p with
  | Tail _=>True
  | Change _ _ v more => localLF v=true /\ authorizedLF more end.
Lemma route_correct raw p : authorizedLF p -> correctPieces (route raw p).
Proof.
  revert raw. induction p as [t|k d v more IH]; intros raw H;[constructor|].
  cbn [route]. destruct (advance _ _). split;[exact (proj1 H)|apply IH;exact (proj2 H)].
Qed.
Lemma routed_text p : forall raw,
  normalized raw=before p -> flat_map meaning (route raw p)=after p.
Proof.
  induction p as [t|k d v more IH];intros raw P.
  - cbn [route flat_map meaning before after] in *. rewrite P. clear. induction t;cbn [app];auto;now f_equal.
  - cbn [before] in P. cbn [route].
    pose proof (advance_exact (length k) raw) as Q.
    destruct (advance raw (length k)) as [kept rest].
    rewrite P,keep_prefix,drop_prefix in Q. cbn [fst snd] in Q.
    destruct Q as [K R]. pose proof (proj2 (advance_exact (length d) rest)) as T.
    rewrite R,drop_prefix in T. cbn [meaning flat_map after]. now rewrite K, (IH _ T).
Qed.
Theorem wire_round_trip crlf raw p :
  normalized raw=before p -> authorizedLF p ->
  normalized (assemble crlf [] (route raw p))=after p.
Proof.
  intros P L. rewrite (assemble_exact crlf _ (route_correct raw p L)), (routed_text p raw P).
  reflexivity.
Qed.
Theorem no_edit_wire raw crlf :
  assemble crlf [] (route raw (Tail (normalized raw)))=raw.
Proof. reflexivity. Qed.
(* A kept chunk is copied as one contiguous run, and any disambiguation
   belongs to the seam between chunks. No change to the chunk is allowed. *)
Lemma keeps_all crlf pieces : forall out,
  exists suffix, assemble crlf out pieces=out++suffix.
Proof.
  induction pieces as [|p rest IH]; intro out.
  - exists []. cbn [assemble]. induction out;cbn [app];auto;now f_equal.
  - cbn [assemble]. destruct (IH (concatenate out (physicalPiece crlf p))) as [tail T].
    rewrite T. unfold concatenate. rewrite <-app_assoc. eexists;reflexivity.
Qed.
Theorem literal_preserved crlf out left raw right :
  exists prefix tail,
  assemble crlf out (left++Kept raw::right)=prefix++raw++tail.
Proof.
  revert out. induction left as [|x xs IH];intro out.
  - cbn [app assemble physicalPiece].
    destruct (keeps_all crlf right (concatenate out raw)) as [t H].
    exists (out++seam out raw),t. rewrite H. unfold concatenate.
    now rewrite <- !app_assoc.
  - apply IH.
Qed.
Print Assumptions wire_round_trip.
Print Assumptions no_edit_wire.
Print Assumptions literal_preserved.

Require Import Rank Selection Bridge Reload.
(* An arbitrary signed request to advance is interpreted relative to
   the current cursor. An invalid jump must not consume the remainder. *)
Record Cursor := cursor { consumedRaw : Text; unread : Text }.
Definition move c target :=
  let current:=length (normalized (consumedRaw c)) in
  match target with
  | None=>None
  | Some i =>
    let n:=i-current in
    if andb (Nat.leb current i) (Nat.leb n (length (normalized (unread c)))) then
      let '(a,b):=advance (unread c) n in Some (cursor (consumedRaw c++a) b)
    else None
  end.
Definition advanceOrStay c target :=
  match move c target with None=>c | Some next=>next end.
Theorem past_eof_unchanged c i :
  length (normalized (unread c)) < i-length (normalized (consumedRaw c)) ->
  advanceOrStay c (Some i)=c.
Proof.
  intro H. unfold advanceOrStay,move.
  assert (L:forall a b, a<b -> Nat.leb b a=false).
  { intros a b X. destruct (Nat.leb b a) eqn:J;[|reflexivity].
    apply le_bool in J. exfalso. exact (Bridge.no_cycle (trans X J)). }
  rewrite (L _ _ H). now destruct (Nat.leb _ _).
Qed.
Definition sound c := seam (consumedRaw c) (unread c)=[].
Lemma surviving_cut n : forall s, seam (fst (advance s n)) (snd (advance s n))=[].
Proof.
  induction n as [|n IH];intros [|x s];try reflexivity.
  pose proof (first_spelling x s) as F. cbn [advance].
  destruct (consume (x::s)) as [one rest]. destruct F as [_ [_ [_ C]]].
  pose proof (raw_cut n rest) as R. specialize (IH rest).
  destruct (advance rest n) as [kept tail]. cbn [fst snd] in IH,R|-*.
  destruct kept as [|k ks].
  - cbn [app] in R. subst rest. assert (E:one++[]=one) by (clear;induction one;cbn [app];auto;now f_equal).
    unfold seam. now rewrite E,C.
  - assert (L:forall p, lastCr (p++k::ks)=lastCr (k::ks)).
    { induction p as [|a [|b p] IH1];[reflexivity|reflexivity|exact IH1]. }
    unfold seam in *. now rewrite L.
Qed.
Lemma after_append a b c :
  seam a (b++c)=[] -> seam b c=[] -> seam (a++b) c=[].
Proof.
  intros X Y. destruct b as [|x xs].
  - assert (E:a++[]=a) by (clear;induction a;cbn [app];auto;now f_equal).
    rewrite E. exact X.
  - assert (L:lastCr (a++x::xs)=lastCr (x::xs)).
    { clear X. induction a as [|h [|t a] IH];[reflexivity|reflexivity|exact IH]. }
    unfold seam in *. now rewrite L.
Qed.
Theorem seek_success c i :
  sound c -> length (normalized (consumedRaw c)) <= i ->
  i-length (normalized (consumedRaw c))<=length (normalized (unread c)) ->
  exists next, move c (Some i)=Some next /\ sound next /\
    consumedRaw next++unread next=consumedRaw c++unread c /\
    length (normalized (consumedRaw next))=i.
Proof.
  intros S L U. unfold move. rewrite (proj1 (le_bool _ _) L),(proj1 (le_bool _ _) U).
  cbn [andb]. set (n:=i-length (normalized (consumedRaw c))) in *.
  pose proof (advance_exact n (unread c)) as [N _].
  pose proof (raw_cut n (unread c)) as R.
  pose proof (surviving_cut n (unread c)) as Y.
  destruct (advance (unread c) n) as [b d]. cbn [fst snd] in N,R,Y.
  eexists. split;[reflexivity|]. cbn [sound consumedRaw unread].
  unfold sound. cbn [consumedRaw unread].
  split;[apply after_append;[now rewrite R|exact Y]|]. split;[now rewrite <-app_assoc,R|].
  assert (K:seam (consumedRaw c) b=[]).
  { unfold sound,seam in S. unfold seam.
    rewrite <-R in S. destruct b;[now destruct (lastCr _)|exact S]. }
  pose proof (logical_join (consumedRaw c) b) as J. unfold concatenate in J.
  rewrite K in J. cbn [app] in J. rewrite J,length_app,N.
  rewrite (Reload.keep_length _ _ (proj1 (le_bool _ _) U)). apply split_order,le_bool,L.
Qed.
Print Assumptions seek_success.
Print Assumptions past_eof_unchanged.

Lemma normalized_shorter raw : length (normalized raw)<=length raw.
Proof.
  revert raw. fix IH 1. intros [|x rest]; [constructor|].
  pose proof (IH rest) as R. destruct rest as [|y tail];[constructor|].
  change (length (if pair x y then LF::normalized tail else logical x::normalized (y::tail))
    <= S (length (y::tail))).
  destruct (pair x y);apply le_n_S;[apply le_S,IH|exact R].
Qed.
Theorem loop_characterization n : forall raw,
  tryAdvance raw n=
    if Nat.leb n (length (normalized raw)) then Some (advance raw n) else None.
Proof.
  induction n as [|n IH];intros [|x xs];try reflexivity.
  pose proof (first_spelling x xs) as E.
  cbn [tryAdvance advance]. destruct (consume (x::xs)) as [a b].
  destruct E as [_ [_ [F _]]]. rewrite F,IH. cbn [length Nat.leb].
  destruct (Nat.leb _ _), (advance b n);reflexivity.
Qed.
Theorem seek_equivalent raw current target :
  seek raw current target =
  if andb (Nat.leb current target) (Nat.leb (target-current) (length (normalized raw)))
  then Some (advance raw (target-current)) else None.
Proof.
  unfold seek. rewrite loop_characterization.
  destruct (Nat.leb current target) eqn:L.
  - rewrite (less_false _ _ L). cbn [andb orb].
    destruct (Nat.leb (target-current) (length (normalized raw))) eqn:C.
    + rewrite (less_false _ _ (leb_chain _ _ _ C (proj1 (le_bool _ _) (normalized_shorter raw)))).
      reflexivity.
    + now destruct (Nat.ltb _ _).
  - destruct (Nat.ltb target current) eqn:A;[reflexivity|].
    now rewrite (less_true _ _ A) in L.
Qed.
Definition nativeMove c target :=
  match target with
  | None=>None
  | Some i=>
    match seek (unread c) (length (normalized (consumedRaw c))) i with
    | Some (kept,rest)=>Some (cursor (consumedRaw c++kept) rest)
    | None=>None end end.
Theorem native_move c target : nativeMove c target=move c target.
Proof.
  destruct target as [i|];[|reflexivity].
  unfold nativeMove,move. rewrite seek_equivalent. destruct (andb _ _);reflexivity.
Qed.
Print Assumptions seek_equivalent.
Print Assumptions native_move.
