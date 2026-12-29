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
Theorem copied_exact : copied = ticks.
Proof. reflexivity. Qed.
Theorem joined_fence :
  joined = ticks ++ LF :: 120 :: LF :: ticks /\
  map role (parse boundary ordinary joined) = Opening :: Code :: Closing :: [] /\
  emit (parse boundary ordinary joined) = joined.
Proof. repeat split. Qed.

(* This applies to every payload, not just the counterexample. Payload
   may contain invalid Markdown, tables, errors and other marker types.
   A valid closer inside it necessarily changes the paired interval. *)
Theorem paste_closes_from_opener broken opening ending m xs right :
  boundary opening = Some m -> closesLine boundary m ending = true ->
  ahead boundary m xs = false ->
  scan boundary broken None (opening :: xs ++ ending :: right) =
     row opening Opening ::
     (map (fun x => row x Code) xs ++
      row ending Closing :: scan boundary broken None right).
Proof.
  intros O C N.
  assert (found : ahead boundary m (xs ++ ending :: right) = true).
  { clear N. induction xs as [|x xs IH].
    - cbn [app ahead]. now rewrite C.
    - cbn [app ahead]. rewrite IH. now destruct (closesLine boundary m x). }
  rewrite (@first_closed broken opening (xs ++ ending :: right) m O found).
  rewrite payload_is_literal; auto.
Qed.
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
Lemma decompose state prefix rest :
  scan boundary broken state (prefix ++ rest) =
  leading state prefix rest ++
    scan boundary broken (outgoingSyntax state prefix rest) rest.
Proof.
  revert state. induction prefix as [|x xs IH]; intro state; [reflexivity|].
  cbn [scan leading outgoingSyntax app].
  destruct (step boundary broken state x (xs++rest)).
  cbn [snd app]. now rewrite IH.
Qed.
Inductive Unchanged : option Marker -> list Text -> list Text -> list Text -> Prop :=
| Start state old new : Unchanged state [] old new
| Keep state x xs old new :
    step boundary broken state x (xs ++ old) = step boundary broken state x (xs ++ new) ->
    Unchanged (snd (step boundary broken state x (xs ++ old))) xs old new ->
    Unchanged state (x::xs) old new.
Lemma prefix_safe state prefix old new :
  Unchanged state prefix old new ->
  leading state prefix old = leading state prefix new /\
  outgoingSyntax state prefix old = outgoingSyntax state prefix new.
Proof.
  intro ready. induction ready as [|state x xs old new same more IH].
  - split; reflexivity.
  - cbn [leading outgoingSyntax]. rewrite <- same.
    destruct (step boundary broken state x (xs ++ old)).
    cbn [snd] in IH |- *. destruct IH as [A B]. split; [now rewrite A|exact B].
Qed.
Definition eqState (a b:option Marker) : {a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Definition repair prefix old new suffix :=
  let saved := leading None prefix (old ++ suffix) in
  let entry := outgoingSyntax None prefix (old ++ suffix) in
  let was := outgoingSyntax entry old suffix in
  saved ++ rescan boundary broken eqState new suffix entry was
    (scan boundary broken was suffix).
Theorem bounded_paste prefix old new suffix :
  Unchanged None prefix (old ++ suffix) (new ++ suffix) ->
  repair prefix old new suffix = scan boundary broken None (prefix ++ new ++ suffix).
Proof.
  intros H. destruct (prefix_safe H) as [L E].
  unfold repair. rewrite suffix_reuse,L,E. symmetry. apply decompose.
Qed.
End Context.
Print Assumptions joined_fence.
Print Assumptions paste_closes_from_opener.
Print Assumptions bounded_paste.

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
Theorem repair_every_paste state prefix old new suffix :
  repairFrom state prefix old new suffix =
    scan boundary broken state (prefix ++ new ++ suffix).
Proof.
  revert state. induction prefix as [|x xs IH]; intro state.
  - cbn [repairFrom app]. apply suffix_reuse.
  - cbn [repairFrom].
    destruct (eqStep (step boundary broken state x (xs ++ old ++ suffix))
                     (step boundary broken state x (xs ++ new ++ suffix))) as [E|E].
    + rewrite IH,E. cbn [app scan].
      destruct (step boundary broken state x (xs ++ new ++ suffix)). reflexivity.
    + rewrite suffix_reuse. now rewrite <- app_assoc.
Qed.
Theorem paste_stable_view C prefix old new suffix :
  visible (fresh paintRow C (layout C (repairFrom None prefix old new suffix) 0 1)) =
  visible (fresh paintRow C
    (layout C (scan boundary broken None (prefix ++ new ++ suffix)) 0 1)).
Proof. now rewrite repair_every_paste. Qed.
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
Theorem code_paste_reopens wave base xs broken opening ending rest :
  let safe := mark wave (widthFor wave base xs) true in
  boundary opening = Some safe ->
  closesLine boundary safe ending = true ->
  scan boundary broken None (opening::xs ++ ending::rest) =
    row opening Opening :: (map (fun x => row x Code) xs ++
        row ending Closing :: scan boundary broken None rest).
Proof.
  cbn zeta. intros O C. apply (@paste_closes_from_opener broken opening ending
    (mark wave (widthFor wave base xs) true) xs rest O C).
  apply arbitrary_code_paste.
Qed.
Print Assumptions repair_every_paste.
Print Assumptions paste_stable_view.
Print Assumptions code_paste_reopens.

(* The earliest matching source delimiter may be hidden in an already
   rendered object. Ending reanalysis at that delimiter would split the
   old object's representation. Include the rest of its enclosing source,
   then join the suffix only at a compatible incoming state. *)
Theorem replace_whole_owner broken opening m payload closing ownerTail rest :
  boundary opening=Some m ->
  ahead boundary m payload=false ->
  closesLine boundary m closing=true ->
  scan boundary broken None (opening :: payload ++ closing :: ownerTail ++ rest) =
    row opening Opening ::
      (map (fun x => row x Code) payload ++ row closing Closing ::
       (leading broken None ownerTail rest ++
        scan boundary broken (outgoingSyntax broken None ownerTail rest) rest)).
Proof.
  intros L A R.
  rewrite (@paste_closes_from_opener broken opening closing m payload (ownerTail++rest) L R A).
  rewrite (@decompose broken None ownerTail rest). reflexivity.
Qed.
Print Assumptions replace_whole_owner.
