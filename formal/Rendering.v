From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Kernel.
Set Implicit Arguments.

(* These lists come from the arguments supplied to Rendering::compose,
   including the extra passes in MonoMetrics::plainOverlays. *)

(* Old block coordinates are inclusive, resident leaf ranges half-open. *)
Lemma leb_refl i : Nat.leb i i = true.
Proof. induction i; simpl; auto. Qed.
Lemma leb_step a b : Nat.leb a b = true -> Nat.leb a (S b) = true.
Proof. revert b. induction a; intros [|b]; simpl; auto; discriminate. Qed.
Lemma leb_chain a b c :
  Nat.leb a b = true -> Nat.leb b c = true -> Nat.leb a c = true.
Proof.
  revert b c. induction a; intros [|b] [|c]; simpl; try discriminate; auto.
  intros L H. exact (IHa b c L H).
Qed.

Inductive Work := Clean | Layout | Content.
Definition required old incoming :=
  match old,incoming with
  | Content,_ | _,Content => Content
  | Layout,_ | _,Layout => Layout
  | _,_ => Clean
  end.
Definition invalidate a z i old incoming :=
  if contains a z i then required old incoming else old.

(* Rows carry measured metrics in device grid units. Glyph measurement,
   font lookup, and rasterization belong to the platform boundary. *)
Record Metrics := metrics {
  pitch : nat; rise : nat; inkWidth : nat; face : nat; shade : nat
}.
Record Config := config {
  regular : Metrics; fixed : Metrics;
  clipStart : nat; clipEnd : nat; numbers : bool; sourceMode : bool;
  justifyDefault : bool; centerDefault : bool; markdownMode : bool
}.
Definition isError r := match role r with ErrorRow => true | _ => false end.
Definition isCode r := match role r with Code => true | _ => false end.
Definition isMarker r := match role r with Opening | Closing => true | _ => false end.
Definition mono c r := orb (sourceMode c) (orb (isError r) (isCode r)).
Definition metric c r := if mono c r then fixed c else regular c.
Definition height c r :=
  if andb (negb (sourceMode c)) (isMarker r) then 0 else pitch (metric c r).
Definition inClip c y h :=
  intersects (Nat.ltb y (y+h)) (Nat.ltb (clipStart c) (clipEnd c))
    (Nat.ltb y (clipEnd c)) (Nat.ltb (clipStart c) (y+h)).
Inductive Gutter := NoMark | E | Number (n : nat).
Definition gutter c r n :=
  if sourceMode c then Number n
  else if showGutter (isError r) (numbers c) (isCode r)
  then if isError r then E else Number n else NoMark.
Record RowKey := key { line : Row; top : nat; ordinal : nat }.
Record Draw := paint {
  glyphSource : Text; font : nat; background : nat; width : nat;
  y0 : nat; baseline : nat; y1 : nat; markAt : Gutter;
  passes : list nat
}.
Definition paintRow c k :=
  let r := line k in let m := metric c r in let y := top k in
  let h := height c r in
  if inClip c y h then
    Some (paint (original r) (face m) (shade m) (inkWidth m)
      y (y + rise m) (y+h) (gutter c r (ordinal k))
      (if sourceMode c then sourcePasses else bodyPasses))
  else None.
Fixpoint layout c rs y n : list RowKey :=
  match rs with
  | [] => []
  | r :: tail =>
    let next := if sourceMode c then S n else if isCode r then S n else 1 in
    key r y n :: layout c tail (y + height c r) next
  end.

(* Layout of a suffix must be rebased even if none of its text changed.
   Its incoming Y and line number come from the NEW prefix. *)
Fixpoint outgoing c rs y n :=
  match rs with
  | [] => (y,n)
  | r :: tail =>
    outgoing c tail (y + height c r)
      (if sourceMode c then S n else if isCode r then S n else 1)
  end.

Definition keyEq (a b : RowKey) : {a=b}+{a<>b}.
Proof. repeat decide equality. Defined.

(* Source view keeps the physical lines. The rich layout receives semantic
   row roles. No validity premise is imposed on the sequence of operations. *)
Definition frameKeys token broken c s :=
  layout c (if sourceMode c then map (fun x => row x Body) (physical s)
            else parse token broken s) 0 1.
Definition openFrame token broken c s :=
  visible (fresh paintRow c (frameKeys token broken c s)).
Definition stableFrame token broken c e actions :=
  let ks := frameKeys token broken in
  visible (cache (settle (live ks paintRow keyEq c operation body pending
    (start ks paintRow c body e) actions))).

(* A pending delimiter owns the source endpoint, even if the original and
   replacement display exactly the same number of UTF-16 units. *)
Record PendingCommand := suspended { saved : History; draft : History }.
Definition resolve c committed := push (saved c) committed.

(* The changed interval must include both effects: the user's replacement
   and the changed interpretation of a larger or smaller set of rows. *)
Definition lower (a b:nat) := if Nat.leb a b then a else b.
Definition upper (a b:nat) := if Nat.leb a b then b else a.
Lemma swap_order a b : Nat.leb a b=false -> Nat.leb b a=true.
Proof. revert b. induction a; intros [|b]; simpl; try discriminate; auto. Qed.

(* Immediate context on both sides, not merely the directly edited span. *)

(* Terminal LF arithmetic for a completed structural owner. The extra
   paragraphs are not the two LF separating the block from prose. *)
Definition fenceFeeds n := 2 + n.
Definition fenceRows n := n - 2.

(* Top-level RawCode::FenceBoundary::read. Input rows are LF-normalized
   logical units. Spaces at the left and horizontal padding at the right
   are distinct; a backtick is forbidden in a backtick info string. *)
Fixpoint spaces (fuel:nat) (s:Text) :=
  match fuel,s with
  | S k, x :: xs => if Nat.eqb x 32 then spaces k xs else s
  | _,_ => s
  end.
Fixpoint markerTail first (s:Text) : nat * Text :=
  match s with
  | [] => (0,[])
  | x :: xs =>
      if Nat.eqb first x then
        let '(n,tail) := markerTail first xs in (S n,tail)
      else (0,s)
  end.
Fixpoint padding (s:Text) :=
  match s with
  | [] => true
  | x::xs => andb (orb (Nat.eqb x 32) (Nat.eqb x 9)) (padding xs)
  end.
Fixpoint tickIn (s:Text) :=
  match s with [] => false | x::xs => orb (Nat.eqb x 96) (tickIn xs) end.
Definition boundary (s:Text) : option Marker :=
  match spaces 3 s with
  | [] => None
  | ch::rest =>
    let tick := Nat.eqb ch 96 in let wave := Nat.eqb ch 126 in
    if orb tick wave then
      match markerTail ch rest with
      | (S (S n),info) =>
        if andb tick (tickIn info) then None else Some (mark wave n (padding info))
      | _ => None
      end
    else None
  end.

(* Even a later bare marker can invalidate an arbitrarily distant row.
   The previous one-row dirty halo alone cannot be the parser's scope. *)
