(* A paste is a splice in a host source, never a concatenation of
   independently rendered fragments. Bounds below refer to physical rows. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Kernel Rendering Paths Schedule.
Set Implicit Arguments.

Definition ticks := 96 :: 96 :: 96 :: [].
Definition tickMarker := mark false 0 true.
Definition pasteExample := ticks ++ LF :: 120 :: LF :: [].
Definition copied := selected ticks 0 3.
Definition joined := body (pasteAt pasteExample [97] [] copied).
Definition ordinary (_:Text) := false.

(* This applies to every payload, not just the counterexample. Payload
   may contain invalid Markdown, tables, errors and other marker types.
   A valid closer inside it necessarily changes the paired interval. *)

(* A cached prefix is legal only when its transitions, including lookahead,
   are the same with the new suffix. Following the dependency to the first
   changed transition is sufficient. Reuse after the right edge requires
   equal exit state or reclassification, proved by suffix_reuse. *)
Section Context.
Variable broken : Text -> bool.
Fixpoint leading state prefix rest : list Row :=
  match prefix with
  | [] => []
  | x::xs => let '(r,next) := step boundary broken state x (xs++rest) in
             row x r :: leading next xs rest
  end.
Fixpoint outgoingSyntax state prefix rest :=
  match prefix with
  | [] => state
  | x::xs => outgoingSyntax (snd (step boundary broken state x (xs++rest))) xs rest
  end.

Inductive Unchanged : option Marker -> list Text -> list Text -> list Text -> Prop :=
| Start state old new : Unchanged state [] old new
| Keep state x xs old new :
    step boundary broken state x (xs ++ old) = step boundary broken state x (xs ++ new) ->
    Unchanged (snd (step boundary broken state x (xs ++ old))) xs old new ->
    Unchanged state (x::xs) old new.

Definition eqState (a b:option Marker) : {a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Definition repair prefix old new suffix :=
  let saved := leading None prefix (old ++ suffix) in
  let entry := outgoingSyntax None prefix (old ++ suffix) in
  let was := outgoingSyntax entry old suffix in
  saved ++ rescan boundary broken eqState new suffix entry was
    (scan boundary broken was suffix).

End Context.

(* Constructive choice of the left boundary. Compare old and new incoming
   lexical transitions, not display strings. Reuse until they diverge, then
   start at the FIRST changed transition. A new suffix is reinterpreted
   whenever its incoming state differs from the stored one. *)
Definition eqStep (p q : Role * option Marker) : {p=q}+{p<>q}.
Proof. repeat decide equality. Defined.

Section Admission.
Variable broken : Text -> bool.
Fixpoint repairFrom state prefix old new suffix : list Row :=
  match prefix with
  | [] =>
      let was := outgoingSyntax broken state old suffix in
      rescan boundary broken eqState new suffix state was
        (scan boundary broken was suffix)
  | x::xs =>
      let prior := step boundary broken state x (xs ++ old ++ suffix) in
      let next := step boundary broken state x (xs ++ new ++ suffix) in
      if eqStep prior next then
        row x (fst prior) :: repairFrom (snd prior) xs old new suffix
      else
        let was := outgoingSyntax broken state (prefix ++ old) suffix in
        rescan boundary broken eqState (prefix ++ new) suffix state was
          (scan boundary broken was suffix)
  end.

End Admission.

(* Literal paste inside code. Widths count markers beyond the minimum
   three. The containing delimiter widens past every eligible payload
   closer, never mutating the payload itself. *)
Definition requiredWidth (wave:bool) line :=
  match boundary line with
  | None => 0
  | Some m => if andb (bare m) (if wave then tilde m else negb (tilde m))
              then S (extra m) else 0
  end.
Fixpoint widthFor (wave:bool) (base:nat) (content:list Text) :=
  match content with
  | [] => base
  | x::xs => longestCloser (requiredWidth wave x) (widthFor wave base xs)
  end.
Lemma wider_not_closed wave x width :
  Nat.leb (requiredWidth wave x) width = true ->
  closesLine boundary (mark wave width true) x = false.
Proof.
  unfold requiredWidth, closesLine. destruct (boundary x) as [[t n b]|]; [|reflexivity].
  unfold EditRender.closes. cbn [bare tilde extra].
  destruct b; [|reflexivity].
  destruct (if wave then t else negb t); simpl; [|reflexivity].
  revert width. induction n; intros [|w]; simpl; auto; try discriminate.
Qed.
Lemma selected_width_safe wave base xs limit :
  Nat.leb (widthFor wave base xs) limit = true ->
  ahead boundary (mark wave limit true) xs = false.
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  cbn [widthFor]. intro H. cbn [ahead].
  assert (B : Nat.leb (requiredWidth wave x) limit=true /\
              Nat.leb (widthFor wave base xs) limit=true).
  { unfold longestCloser in H.
    destruct (Nat.leb (requiredWidth wave x) (widthFor wave base xs)) eqn:O.
    - split; [exact (leb_chain _ _ _ O H)|assumption].
    - split; [assumption|exact (leb_chain _ _ _ (swap_order _ _ O) H)]. }
  destruct B as [L R]. rewrite (wider_not_closed wave x limit L), (IH R). reflexivity.
Qed.
Theorem arbitrary_code_paste wave base xs :
  ahead boundary (mark wave (widthFor wave base xs) true) xs=false.
Proof. apply (selected_width_safe wave base xs). apply leb_refl. Qed.

(* The earliest matching source delimiter may be hidden in an already
   rendered object. Ending reanalysis at that delimiter would split the
   old object's representation. Include the rest of its enclosing source,
   then join the suffix only at a compatible incoming state. *)
