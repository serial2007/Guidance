(* Guidance. Pure specification of source edits, owned rows and stable views.
   All results quantify over finite lists of arbitrary length. No check on
   well-formed Markdown or on the alphabet of the document is required. *)
From Corelib Require Import Lists.ListDef.
Set Implicit Arguments.
Notation "[ ]" := nil.
Notation "[ x ]" := (cons x nil).

Fixpoint firstn {A} (n : nat) (s : list A) : list A :=
  match n, s with S k, x :: xs => x :: firstn k xs | _, _ => [] end.
Fixpoint skipn {A} (n : nat) (s : list A) : list A :=
  match n, s with 0, _ => s | S k, _ :: xs => skipn k xs | _, _ => [] end.
Fixpoint fold_right {A B} (f : A -> B -> B) (z : B) (s : list A) : B :=
  match s with [] => z | x :: xs => f x (fold_right f z xs) end.
Fixpoint flat_map {A B} (f : A -> list B) (s : list A) : list B :=
  match s with [] => [] | x :: xs => f x ++ flat_map f xs end.
Lemma app_assoc {A} (l m r : list A) : l ++ m ++ r = (l ++ m) ++ r.
Proof. induction l; simpl; [reflexivity | now rewrite IHl]. Qed.
Lemma length_app {A} (l r : list A) : length (l ++ r) = length l + length r.
Proof. induction l; simpl; [reflexivity | now rewrite IHl]. Qed.
Lemma eqb_true a b : Nat.eqb a b = true -> a = b.
Proof.
  revert b. induction a; destruct b; simpl; try discriminate; auto.
Qed.

Definition Text := list nat.
Definition LF : nat := 10.

(* A physical row and its terminator. The source may end without an LF.
   CR, NUL, tabs, escapes and malformed delimiters are not normalized. *)
Record Rows := rows { headRow : Text; tailRows : list Text }.
Definition prepend (u : nat) (r : Rows) : Rows :=
  if Nat.eqb u LF then rows [] (headRow r :: tailRows r)
  else rows (u :: headRow r) (tailRows r).
Definition split (s : Text) := fold_right prepend (rows [] []) s.
Definition flatten (r : Rows) : Text :=
  headRow r ++ flat_map (fun x => LF :: x) (tailRows r).
Lemma flatten_prepend u r : flatten (prepend u r) = u :: flatten r.
Proof.
  destruct r as [x xs]. unfold prepend. destruct (Nat.eqb u LF) eqn:H.
  - apply eqb_true in H. subst. reflexivity.
  - reflexivity.
Qed.
Theorem every_unit_covered s : flatten (split s) = s.
Proof.
  unfold split. induction s as [|u s IH]. reflexivity.
  cbn [fold_right]. rewrite flatten_prepend, IH. reflexivity.
Qed.

(* Source offsets are half-open. An empty owner has an insertion point. *)
Definition selected (s : Text) (at_ count : nat) :=
  firstn count (skipn at_ s).
Definition splice (s : Text) (at_ count : nat) (value : Text) :=
  firstn at_ s ++ value ++ skipn (at_ + count) s.
Lemma keep_prefix (l r : Text) : firstn (length l) (l ++ r) = l.
Proof. induction l; simpl; [reflexivity | now rewrite IHl]. Qed.
Lemma drop_prefix (l r : Text) : skipn (length l) (l ++ r) = r.
Proof. induction l; simpl; [reflexivity | assumption]. Qed.
Theorem copy_exact (l x r : Text) :
  selected (l ++ x ++ r) (length l) (length x) = x.
Proof. unfold selected. now rewrite drop_prefix, keep_prefix. Qed.
Theorem write_exact (l x r v : Text) :
  splice (l ++ x ++ r) (length l) (length x) v = l ++ v ++ r.
Proof.
  unfold splice. rewrite keep_prefix, <- length_app, (app_assoc l x), drop_prefix.
  reflexivity.
Qed.
Theorem write_inverse (l x r v : Text) :
  splice (splice (l ++ x ++ r) (length l) (length x) v)
         (length l) (length v) x = l ++ x ++ r.
Proof. now rewrite !write_exact. Qed.
Theorem empty_owner (l r v : Text) :
  splice (l ++ r) (length l) 0 v = l ++ v ++ r.
Proof. exact (write_exact l [] r v). Qed.
Theorem implicit_code_row (l opener closer r v : Text) :
  let left := l ++ opener ++ [LF] in
  splice (left ++ closer ++ r) (length left) 0 (v ++ [LF]) =
  left ++ v ++ LF :: closer ++ r.
Proof. cbn zeta. rewrite empty_owner, <- (app_assoc v [LF] (closer ++ r)). reflexivity. Qed.

(* One pass through the immutable original. A plan describes the untouched
   piece before each grant, the owned piece itself and the replacement.
   Unchanged tails are data too, including the very last line terminator. *)
Inductive Plan :=
| Tail (suffix : Text)
| Change (kept old new : Text) (next : Plan).
Fixpoint before (p : Plan) : Text :=
  match p with Tail t => t | Change k x _ q => k ++ x ++ before q end.
Fixpoint after (p : Plan) : Text :=
  match p with Tail t => t | Change k _ y q => k ++ y ++ after q end.
Fixpoint execute (p : Plan) (s : Text) : Text :=
  match p with
  | Tail _ => s
  | Change k x y q =>
      firstn (length k) s ++ y ++ execute q (skipn (length k + length x) s)
  end.
Theorem batch_preserves_unowned p : execute p (before p) = after p.
Proof.
  induction p as [t|k x y q IH]. reflexivity.
  cbn [execute before after].
  rewrite keep_prefix, <- length_app, (app_assoc k x), drop_prefix, IH.
  reflexivity.
Qed.
Fixpoint inverse (p : Plan) : Plan :=
  match p with Tail t => Tail t | Change k x y q => Change k y x (inverse q) end.
Theorem restore_batch p : execute (inverse p) (execute p (before p)) = before p.
Proof.
  assert (B : before (inverse p) = after p) by
    (induction p; simpl; [reflexivity | now rewrite IHp]).
  assert (A : after (inverse p) = before p).
  { clear B. induction p; simpl; [reflexivity | now rewrite IHp]. }
  rewrite batch_preserves_unowned, <- B, batch_preserves_unowned. exact A.
Qed.

(* Syntax is total. Every row retains its exact source, even when hidden.
   Tokens may be provided by a container-aware lexer. A width counts extra
   marks above the minimum length, so every Marker is a legal width. *)
Record Marker := mark { tilde : bool; extra : nat; bare : bool }.
Definition closes (opening ending : Marker) :=
  andb (bare ending)
       (andb (if tilde opening then tilde ending else negb (tilde ending))
             (Nat.leb (extra opening) (extra ending))).
Inductive Role := Body | ErrorRow | Opening | Code | Closing.
Record Row := row { original : Text; role : Role }.
Definition physical s := headRow (split s) :: tailRows (split s).

Section Syntax.
Variable token : Text -> option Marker.
Variable broken : Text -> bool.
Definition closesLine (m : Marker) (x : Text) :=
  match token x with None => false | Some f => closes m f end.
Fixpoint ahead (m : Marker) (xs : list Text) : bool :=
  match xs with [] => false | x :: rest => orb (closesLine m x) (ahead m rest) end.
Definition step (active : option Marker) (x : Text) (xs : list Text)
    : Role * option Marker :=
  match active with
  | Some m => if closesLine m x then (Closing,None) else (Code,active)
  | None =>
    match token x with
    | Some m => if ahead m xs then (Opening,Some m) else (ErrorRow,None)
    | None => if broken x then (ErrorRow,None) else (Body,None)
    end
  end.
Fixpoint scan (active : option Marker) (s : list Text) : list Row :=
  match s with
  | [] => []
  | x :: xs => let '(r,next) := step active x xs in row x r :: scan next xs
  end.
Theorem unpaired_is_local x xs m :
  token x = Some m -> ahead m xs = false ->
  scan None (x :: xs) = row x ErrorRow :: scan None xs.
Proof. intros H N. cbn [scan]. unfold step. now rewrite H,N. Qed.
Theorem broken_is_local x xs :
  token x = None -> broken x = true ->
  scan None (x :: xs) = row x ErrorRow :: scan None xs.
Proof. intros H N. cbn [scan]. unfold step. now rewrite H,N. Qed.
Theorem opaque_payload m x xs :
  closesLine m x = false ->
  scan (Some m) (x :: xs) = row x Code :: scan (Some m) xs.
Proof. intros H. cbn [scan]. unfold step. now rewrite H. Qed.
Theorem lossless_scan s state : map original (scan state s) = s.
Proof.
  revert state. induction s as [|x xs IH]; intros state; [reflexivity|].
  cbn [scan]. destruct (step state x xs). simpl. now rewrite IH.
Qed.
Definition parse s := scan None (physical s).
Definition emit (rs : list Row) : Text :=
  match map original rs with [] => [] | h :: t => flatten (rows h t) end.
Theorem parse_emit s : emit (parse s) = s.
Proof.
  unfold emit, parse. rewrite lossless_scan. unfold physical.
  pose proof (every_unit_covered s) as H. destruct (split s). exact H.
Qed.
End Syntax.

(* A history step is one authorized edit, including a simultaneous batch.
   New input discards the redo branch. Navigation is a stuttering step. *)
Record History := history { past : list Text; now : Text; future : list Text }.
Definition push (h : History) (s : Text) := history (now h :: past h) s [].
Definition undo (h : History) :=
  match past h with
  | [] => h | x :: xs => history xs x (now h :: future h)
  end.
Definition redo (h : History) :=
  match future h with
  | [] => h | x :: xs => history (now h :: past h) x xs
  end.
Theorem undo_push h s : now (undo (push h s)) = now h.
Proof. reflexivity. Qed.
Theorem redo_push h s : redo (undo (push h s)) = push h s.
Proof. reflexivity. Qed.
Theorem undo_redo h : future h <> [] -> undo (redo h) = h.
Proof. destruct h as [p x [|y ys]]; simpl; [intros H; exfalso; apply H|]; reflexivity. Qed.
Theorem redo_undo h : past h <> [] -> redo (undo h) = h.
Proof. destruct h as [[|y ys] x f]; simpl; [intros H; exfalso; apply H|]; reflexivity. Qed.

Inductive Action :=
| Replace (pos count : nat) (payload : Text)
| Back | Forward | Observe.
Definition edit (h : History) (a : Action) :=
  match a with
  | Replace i n x =>
      if Nat.leb (i+n) (length (now h)) then push h (splice (now h) i n x) else h
  | Back => undo h
  | Forward => redo h
  | Observe => h
  end.
Fixpoint replay h actions :=
  match actions with [] => h | a :: xs => replay (edit h a) xs end.

(* Saving streams the exact rows, not rendered glyphs. Arbitrary cuts
   model physical B+ tree leaves, not logical paragraph boundaries. *)
Fixpoint pieces (cuts : list nat) (s : Text) : list Text :=
  match cuts with
  | [] => [s]
  | n :: rest => firstn n s :: pieces rest (skipn n s)
  end.
Definition readFile (file : list Text) : Text := flat_map (fun x => x) file.
Lemma take_drop (s : Text) n : firstn n s ++ skipn n s = s.
Proof.
  revert s. induction n; intros s; destruct s; simpl; try reflexivity.
  now rewrite IHn.
Qed.
Lemma read_pieces cuts s : readFile (pieces cuts s) = s.
Proof.
  revert s. induction cuts as [|n rest IH]; intros s.
  - simpl. unfold readFile. simpl. induction s; simpl; [reflexivity | now rewrite IHs].
  - change (firstn n s ++ readFile (pieces rest (skipn n s)) = s).
    rewrite IH. apply take_drop.
Qed.
Definition saveFile token broken cuts s := pieces cuts (emit (parse token broken s)).
Theorem file_exact token broken cuts s :
  readFile (saveFile token broken cuts s) = s.
Proof. unfold saveFile. now rewrite read_pieces, parse_emit. Qed.

(* Stable rendering. A dependency key contains the whole input needed
   to paint a unit, including both edges of any nonlocal construct.
   A cache entry is an actual stored result, not a delayed call to draw.
   A mismatching key, including a changed resource, invalidates that entry. *)
Section StableView.
Context {Config Key Tile : Type}.
Variable keys : Config -> Text -> list Key.
Variable draw : Config -> Key -> Tile.
Variable equal : forall a b : Key, {a = b} + {a <> b}.
Variable C : Config.
Definition Frame := list (Key * Tile).
Definition fresh (ks : list Key) : Frame := map (fun k => (k,draw C k)) ks.
Definition visible (f : Frame) : list Tile := map snd f.
Definition R (s : Text) := visible (fresh (keys C s)).

Fixpoint update (ks : list Key) (old : Frame) : Frame :=
  match ks,old with
  | [], _ => []
  | _, [] => fresh ks
  | k :: rest, (u,t) :: xs =>
    (k, if equal k u then t else draw C k) :: update rest xs
  end.
Theorem local_equals_fresh ks previous :
  update ks (fresh previous) = fresh ks.
Proof.
  revert previous. induction ks as [|k rest IH]; intros [|u prev]; try reflexivity.
  cbn [update fresh map]. destruct (equal k u) as [H|H].
  - subst. f_equal. apply IH.
  - f_equal. apply IH.
Qed.

(* Event carries resolved external data: clipboard contents, text
   commits, user commands, undo/redo or source changes. There are no
   restrictions on which sequence is chosen or the resulting syntax.
   The optional overlay is presentation only until a commit event. *)
Context {Event State Overlay : Type}.
Variable advance : State -> Event -> State.
Variable source : State -> Text.
Variable transient : State -> option Overlay.
Record View := view { model : State; cache : Frame; preview : option Overlay }.
Definition start (m : State) := view m (fresh (keys C (source m))) None.
Definition dispatch (v : View) (e : Event) :=
  let m := advance (model v) e in
  view m (update (keys C (source m)) (cache v)) (transient m).
Definition settle (v : View) := view (model v) (cache v) None.
Fixpoint live (v : View) (events : list Event) :=
  match events with [] => v | e :: es => live (dispatch v e) es end.
Fixpoint run (m : State) (events : list Event) :=
  match events with [] => m | e :: es => run (advance m e) es end.
Definition coherent (v : View) := cache v = fresh (keys C (source (model v))).
Lemma dispatch_preserves v e : coherent v -> coherent (dispatch v e).
Proof.
  unfold coherent, dispatch. simpl. intros H. rewrite H. apply local_equals_fresh.
Qed.
Theorem stable_state m es :
  settle (live (start m) es) = start (run m es).
Proof.
  assert (stronger : forall v, coherent v ->
    settle (live v es) = start (run (model v) es)).
  { induction es as [|e rest IH]; intros v H.
    - unfold settle, start. simpl. unfold coherent in H. now rewrite H.
    - cbn [live run]. apply (IH (dispatch v e)). now apply dispatch_preserves. }
  apply (stronger (start m)). reflexivity.
Qed.
Theorem reopen_every_trace token broken cuts m es :
  let final := source (run m es) in
  visible (cache (settle (live (start m) es))) =
    R (readFile (saveFile token broken cuts final)).
Proof.
  cbn zeta. rewrite stable_state, file_exact. reflexivity.
Qed.
End StableView.
Print Assumptions batch_preserves_unowned.
Print Assumptions restore_batch.
Print Assumptions file_exact.
Print Assumptions reopen_every_trace.

(* Syntax reuse has a stronger precondition than equal local text. A
   closing line can change the ownership of an earlier opener, so prefix
   transitions consult the new suffix. An unchanged suffix is reusable
   iff it is reached in the same incoming lexical state. *)
Section IncrementalSyntax.
Variable token : Text -> option Marker.
Variable broken : Text -> bool.
Variable equalState : forall a b : option Marker, {a = b} + {a <> b}.
Fixpoint rescan (prefix suffix : list Text) (active was : option Marker)
                (stored : list Row) : list Row :=
  match prefix with
  | [] => if equalState active was then stored else scan token broken active suffix
  | x :: xs =>
      let '(r,next) := step token broken active x (xs ++ suffix) in
      row x r :: rescan xs suffix next was stored
  end.
Theorem suffix_reuse prefix suffix active was :
  rescan prefix suffix active was (scan token broken was suffix)
  = scan token broken active (prefix ++ suffix).
Proof.
  revert active. induction prefix as [|x xs IH]; intros active.
  - simpl. destruct (equalState active was); [now subst|reflexivity].
  - cbn [rescan app scan]. destruct (step token broken active x (xs ++ suffix)).
    now rewrite IH.
Qed.
Theorem incremental_parse s cut was :
  let xs := physical s in
  let suffix := skipn cut xs in
  rescan (firstn cut xs) suffix None was (scan token broken was suffix)
    = parse token broken s.
Proof.
  cbn zeta. rewrite suffix_reuse. unfold parse.
  assert (split_at : forall (ys : list Text) i, firstn i ys ++ skipn i ys = ys).
  { intros ys i. revert ys. induction i; intros [|y ys]; simpl; try reflexivity.
    now rewrite IHi. }
  now rewrite split_at.
Qed.
End IncrementalSyntax.
Print Assumptions incremental_parse.
