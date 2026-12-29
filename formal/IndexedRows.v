(* The specification scans the tail of the string to decide each opening.
   The live path uses cached lexical atoms and per-kind maximum closers.
   Reusing an atom does not authorize reusing its old semantic role. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Operations Rendering Rank.
Set Implicit Arguments.

Definition Widths := (nat*nat)%type.
Definition lane (kind:bool) (w:Widths) := if kind then snd w else fst w.
(* Zero means absent. Marker.extra counts units after the required three. *)
Definition level m := S (S (S (extra m))).
Definition add (m:option Marker) (w:Widths) :=
  match m with
  | Some t =>
    if bare t then
      if tilde t then (fst w,longestCloser (level t) (snd w))
      else (longestCloser (level t) (fst w),snd w)
    else w
  | None => w
  end.
Definition found m w := closerHere (lane (tilde m) w) (level m).
Lemma add_correct m t w :
  found m (add t w) =
   orb (match t with Some b => EditRender.closes m b | _ => false end) (found m w).
Proof.
  destruct t as [[kind n plain]|]; [|reflexivity].
  destruct m as [k i b]. unfold found,lane,EditRender.closes,add,level.
  cbn [tilde bare extra]. destruct plain,k,kind; cbn [andb negb fst snd];
    try reflexivity; rewrite closer_pruning;reflexivity.
Qed.

Record Atom := atom { raw:Text; delimiter:option Marker; damaged:bool }.
Definition tokenize broken s := atom s (boundary s) (broken s).
Definition sameText (a b:Text) : {a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Fixpoint relex broken xs (cache:list Atom) :=
  match xs with
  | [] => []
  | x::rest =>
    match cache with
    | [] => map (tokenize broken) xs
    | a::tail =>
      (if sameText x (raw a) then a else tokenize broken x) :: relex broken rest tail
    end
  end.
Lemma relex_correct broken xs old :
  relex broken xs (map (tokenize broken) old) = map (tokenize broken) xs.
Proof.
  revert old. induction xs as [|x xs IH]; intros [|a tail]; try reflexivity.
  cbn [relex map]. rewrite IH. destruct (sameText _ _) as [E|E];[now subst|reflexivity].
Qed.

(* A logical suffix summary is independent of the physical tree shape.
   Every closer represented inside a code payload is also retained. *)
Fixpoint maxima (xs:list Atom) :=
  match xs with [] => (0,0) | a::tail => add (delimiter a) (maxima tail) end.
Lemma lookup_correct broken m xs :
  found m (maxima (map (tokenize broken) xs)) = ahead boundary m xs.
Proof.
  induction xs as [|x xs IH].
  - unfold found,lane. destruct (tilde m);reflexivity.
  - cbn [map maxima delimiter tokenize ahead]. rewrite add_correct,IH. reflexivity.
Qed.

Definition classify state a suffix :=
  match state with
  | None =>
    match delimiter a with
    | None => (if damaged a then ErrorRow else Body,None)
    | Some m => if found m (maxima suffix) then (Opening,Some m) else (ErrorRow,None)
    end
  | Some m =>
    match delimiter a with
    | None => (Code,Some m)
    | Some b =>
      if Kernel.closes (bare b) (if tilde m then tilde b else negb (tilde b))
                        (level m) (level b) then (Closing,None) else (Code,Some m)
    end
  end.
Lemma classify_correct broken state x xs :
  classify state (tokenize broken x) (map (tokenize broken) xs) =
  EditRender.step boundary broken state x xs.
Proof.
  unfold classify,EditRender.step,closesLine. cbn [tokenize delimiter damaged].
  destruct state as [m|],(boundary x) as [b|];try reflexivity.
  - now rewrite <-close_equivalence.
  - now rewrite lookup_correct.
  - now destruct (broken x).
Qed.
Fixpoint project state atoms :=
  match atoms with
  | [] => []
  | a::tail =>
    let '(kind,next) := classify state a tail in
    row (raw a) kind :: project next tail
  end.
Theorem projected_rows broken xs : forall state,
  project state (map (tokenize broken) xs) = scan boundary broken state xs.
Proof.
  induction xs as [|x xs IH];intro state;[reflexivity|].
  cbn [map project scan]. rewrite classify_correct.
  destruct (EditRender.step _ _ _ _ _). rewrite IH. reflexivity.
Qed.

Definition liveKeys c atoms :=
  let rows := if sourceMode c then map (fun a => row (raw a) Body) atoms
              else project None atoms in
  layout c rows 0 1.
Theorem live_keys_exact broken c src :
  liveKeys c (map (tokenize broken) (physical src)) = frameKeys boundary broken c src.
Proof.
  unfold liveKeys, frameKeys, parse. destruct (sourceMode c).
  - f_equal. induction (physical src); cbn [map]; [reflexivity|now rewrite IHl].
  - now rewrite projected_rows.
Qed.
Print Assumptions classify_correct.
Print Assumptions live_keys_exact.

(* The decision to skip a complete subtree uses precisely two words.
   A marker of the other kind never satisfies the comparison. *)
Definition merge (a b:Widths) :=
  (longestCloser (fst a) (fst b),longestCloser (snd a) (snd b)).
Lemma merge_correct m a b :
  found m (merge a b)=orb (found m a) (found m b).
Proof.
  unfold found,merge,lane. destruct (tilde m); apply closer_pruning.
Qed.
Lemma combined m xs ys :
  found m (maxima (xs++ys))=orb (found m (maxima xs)) (found m (maxima ys)).
Proof.
  induction xs as [|x xs IH].
  - cbn [app]. unfold found,lane. destruct (tilde m);reflexivity.
  - cbn [app maxima]. rewrite !add_correct,IH.
    destruct (delimiter x) as [d|];[now destruct (EditRender.closes m d)|reflexivity].
Qed.
Definition singleton a := add (delimiter a) (0,0).
Theorem summary_pull m xs x ys :
  found m (merge (merge (maxima xs) (singleton x)) (maxima ys)) =
  found m (maxima (xs ++ x::ys)).
Proof.
  rewrite !merge_correct,combined. unfold singleton.
  cbn [maxima]. rewrite !add_correct.
  assert (Z : found m (0,0)=false) by (unfold found,lane; destruct (tilde m);reflexivity).
  rewrite Z. destruct (found m (maxima xs)); [reflexivity|].
  destruct (delimiter x) as [d|]; [now destruct (EditRender.closes m d)|reflexivity].
Qed.
Print Assumptions summary_pull.

(* The raw pane tracks an active fence even while its closer is still
   being typed. The rich pane above uses lookahead and marks it E.
   Cache only the exit of a run in which the entering opener was
   consumed. An opener that survives must keep the caller's own rank. *)
Definition Cursor := option (Marker*nat).
Definition consume (c:Cursor) i x : Cursor :=
  match c,delimiter x with
  | None,Some m => Some (m,i)
  | Some (m,_),Some t => if EditRender.closes m t then None else c
  | _,None => c
  end.
Fixpoint walk (atoms:list Atom) (i:nat) (c:Cursor) :=
  match atoms with
  | [] => c
  | x::tail => walk tail (S i) (consume c i x)
  end.
Lemma no_hit_keeps_rank xs m rank : forall i,
  found m (maxima xs)=false -> walk xs i (Some (m,rank))=Some (m,rank).
Proof.
  induction xs as [|x xs IH];intros i;[reflexivity|].
  cbn [maxima walk]. rewrite add_correct. unfold consume at 1.
  destruct (delimiter x) as [d|]; [destruct (EditRender.closes m d);[discriminate|]|];
    apply IH.
Qed.
Lemma hit_forgets_rank xs m a b : forall i,
  found m (maxima xs)=true ->
  walk xs i (Some (m,a))=walk xs i (Some (m,b)).
Proof.
  induction xs as [|x xs IH];intros i.
  - unfold found,lane. destruct (tilde m);discriminate.
  - cbn [maxima walk]. rewrite add_correct. unfold consume at 1 2.
    destruct (delimiter x) as [d|]; [destruct (EditRender.closes m d);[reflexivity|]|];apply IH.
Qed.
Definition shift by_ (c:Cursor) : Cursor :=
  match c with Some (m,i) => Some (m,by_+i) | None => None end.
Lemma move_origin xs by_ : forall i c,
  walk xs (by_+i) (shift by_ c) = shift by_ (walk xs i c).
Proof.
  induction xs as [|x xs IH];intros i c; [reflexivity|].
  cbn [walk]. rewrite plus_n_Sm,<-IH.
  f_equal. destruct c as [[m a]|]; unfold consume; cbn [shift];
    destruct (delimiter x) as [d|];try reflexivity.
  now destruct (EditRender.closes m d).
Qed.
Theorem relative_exit xs origin m rank :
  walk xs origin (Some (m,rank))=
    if found m (maxima xs)
    then shift origin (walk xs 0 (Some (m,0)))
    else Some (m,rank).
Proof.
  destruct (found _ _) eqn:M; [|now apply no_hit_keeps_rank].
  pose proof (move_origin xs origin 0 (Some (m,0))) as R.
  cbn [shift] in R. rewrite <- !plus_n_O in R. rewrite <-R. now apply hit_forgets_rank.
Qed.
Theorem empty_entry xs origin :
  walk xs origin None=shift origin (walk xs 0 None).
Proof.
  pose proof (move_origin xs origin 0 None) as R.
  cbn [shift] in R. now rewrite <-plus_n_O in R.
Qed.
Print Assumptions relative_exit.
Print Assumptions empty_entry.

(* The first bare delimiter of a kind is a threshold: every entering
   width up to that threshold consumes exactly the same first marker. *)
Fixpoint firstBare (kind:bool) (xs:list Atom) : option Marker :=
  match xs with
  | [] => None
  | x::rest =>
    match delimiter x with
    | Some m => if andb (bare m) (if kind then tilde m else negb (tilde m))
                then Some m else firstBare kind rest
    | None => firstBare kind rest
    end
  end.
Theorem first_exit xs a b t i j :
  tilde a=tilde b ->
  firstBare (tilde a) xs=Some t ->
  EditRender.closes a t=true -> EditRender.closes b t=true ->
  forall start, walk xs start (Some (a,i))=walk xs start (Some (b,j)).
Proof.
  intro K. induction xs as [|x xs IH]; [discriminate|].
  cbn [firstBare]. cbn [walk]. unfold consume at 1 2.
  destruct (delimiter x) as [d|];[|intros H P Q start;apply IH;auto].
  destruct (andb _ _) eqn:C.
  - intro H. inversion H;subst. intros A B start. now rewrite A,B.
  - unfold EditRender.closes at 3 4. rewrite <-K.
    destruct (bare d), (if tilde a then tilde d else negb (tilde d)); try discriminate;
      intros H P Q start;apply IH;auto.
Qed.
Print Assumptions first_exit.
