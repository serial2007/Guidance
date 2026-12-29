From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Kernel.
Set Implicit Arguments.

(* These lists come from the arguments supplied to Rendering::compose,
   including the extra passes in MonoMetrics::plainOverlays. *)
Theorem body_order :
  bodyPasses = 10 :: 20 :: 30 :: 40 :: 55 :: 60 :: 90 :: 100 :: nil.
Proof. reflexivity. Qed.
Theorem source_order :
  sourcePasses = 10 :: 60 :: 70 :: 80 :: 90 :: nil.
Proof. reflexivity. Qed.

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
Lemma pred_safe a : Nat.leb (predecessor a) a = true.
Proof. destruct a; [reflexivity|]. replace (predecessor (S a)) with a by (destruct a; reflexivity). apply leb_step. apply leb_refl. Qed.
Lemma succ_safe b z : Nat.leb b z = true -> Nat.leb b (successor b z) = true.
Proof.
  unfold successor. destruct (Nat.ltb b z); [|auto].
  intros. apply le_plus.
Qed.
Theorem update_covers a b z i :
  Nat.leb a i = true -> Nat.leb i b = true -> Nat.leb b z = true ->
  contains (predecessor a) (S (successor b z)) i = true.
Proof.
  intros L H Z. unfold contains, Nat.ltb. simpl.
  rewrite (leb_chain (predecessor a) a i (pred_safe a) L).
  exact (leb_chain i b _ H (succ_safe b z Z)).
Qed.
Theorem exclude_end a z : contains a z z = false.
Proof.
  unfold contains, Nat.ltb. assert (Nat.leb (S z) z=false).
  { induction z; simpl; auto. }
  rewrite H. destruct (Nat.leb a z); reflexivity.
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
Theorem content_not_downgraded a z i w :
  invalidate a z i Content w = Content.
Proof. unfold invalidate. destruct (contains a z i); reflexivity. Qed.
Theorem outside_retained a z i w next :
  contains a z i = false -> invalidate a z i w next = w.
Proof. intro H. unfold invalidate. now rewrite H. Qed.
Theorem affected_not_reused a z i w :
  contains a z i = true -> invalidate a z i w Content = Content.
Proof. intro H. unfold invalidate. rewrite H. now destruct w. Qed.
Theorem fresh_ticket o epoch valid :
  admit o epoch valid = true -> o = true /\ epoch = true /\ valid = true.
Proof. destruct o,epoch,valid; simpl; try discriminate; auto. Qed.
Theorem frame_inputs m p s d z :
  sameGeometry m p s d z = true ->
  m=true /\ p=true /\ s=true /\ d=true /\ z=true.
Proof. destruct m,p,s,d,z; simpl; try discriminate; auto. Qed.
Theorem frame_current sel activeFrame updating scroll generation :
  sameView sel true (projected activeFrame updating scroll generation) = true ->
  sel=true /\ activeFrame=true /\ updating=false /\ scroll=true /\ generation=true.
Proof. destruct sel,activeFrame,updating,scroll,generation; simpl; try discriminate; auto. Qed.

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
Theorem error_gutter c x n :
  sourceMode c=false -> gutter c (row x ErrorRow) n=E.
Proof. intro H. unfold gutter. rewrite H. reflexivity. Qed.
Theorem error_grid c x y : height c (row x ErrorRow)=height c (row y Code).
Proof. unfold height, mono, metric. destruct (sourceMode c); reflexivity. Qed.
Theorem touching_hidden c y h : y+h=clipStart c -> inClip c y h=false.
Proof.
  intro H. unfold inClip. rewrite H. unfold intersects.
  assert (no : Nat.ltb (clipStart c) (clipStart c) = false).
  { clear H. unfold Nat.ltb. generalize (clipStart c). intro x. induction x; simpl; auto. }
  rewrite no. destruct (Nat.ltb y (clipStart c)), (Nat.ltb (clipStart c) (clipEnd c)),
    (Nat.ltb y (clipEnd c)); reflexivity.
Qed.
Theorem grid_adjacency c r s rows0 y n :
  exists k k' tail, layout c (r :: s :: rows0) y n = k :: k' :: tail /\
  top k' = top k + height c r.
Proof. cbn [layout]. eexists. eexists. eexists. split; reflexivity. Qed.

(* Layout of a suffix must be rebased even if none of its text changed.
   Its incoming Y and line number come from the NEW prefix. *)
Fixpoint outgoing c rs y n :=
  match rs with
  | [] => (y,n)
  | r :: tail =>
    outgoing c tail (y + height c r)
      (if sourceMode c then S n else if isCode r then S n else 1)
  end.
Theorem layout_split c left right y n :
  layout c (left ++ right) y n =
  layout c left y n ++
    layout c right (fst (outgoing c left y n)) (snd (outgoing c left y n)).
Proof.
  revert y n. induction left as [|r rs IH]; intros y n; [reflexivity|].
  cbn [layout app outgoing]. f_equal. apply IH.
Qed.
Theorem prefix_preserved c left changed right y n :
  firstn (length left) (layout c (left ++ changed ++ right) y n) =
  layout c left y n.
Proof.
  revert y n. induction left as [|r rs IH]; intros y n; [reflexivity|].
  cbn [layout app firstn length]. f_equal. apply IH.
Qed.
Theorem splice_suffix i oldWidth newWidth :
  (oldWidth + i) - oldWidth + newWidth = i + newWidth.
Proof. rewrite sub_plus. reflexivity. Qed.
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
Theorem editor_reopen token broken c cuts e actions :
  let s := body (run operation e actions) in
  stableFrame token broken c e actions =
    openFrame token broken c (readFile (saveFile token broken cuts s)).
Proof. apply reopen_every_trace. Qed.
Print Assumptions update_covers.
Print Assumptions layout_split.
Print Assumptions editor_reopen.

(* A pending delimiter owns the source endpoint, even if the original and
   replacement display exactly the same number of UTF-16 units. *)
Record PendingCommand := suspended { saved : History; draft : History }.
Definition resolve c committed := push (saved c) committed.
Theorem discard_intermediate original scratch final :
  now (undo (resolve (suspended original scratch) final)) = now original.
Proof. reflexivity. Qed.
Theorem redo_structural original scratch final :
  now (redo (undo (resolve (suspended original scratch) final))) = final.
Proof. reflexivity. Qed.

(* The changed interval must include both effects: the user's replacement
   and the changed interpretation of a larger or smaller set of rows. *)
Definition lower (a b:nat) := if Nat.leb a b then a else b.
Definition upper (a b:nat) := if Nat.leb a b then b else a.
Lemma swap_order a b : Nat.leb a b=false -> Nat.leb b a=true.
Proof. revert b. induction a; intros [|b]; simpl; try discriminate; auto. Qed.
Lemma lower_both a b :
  Nat.leb (lower a b) a=true /\ Nat.leb (lower a b) b=true.
Proof.
  unfold lower. destruct (Nat.leb a b) eqn:H; split; try apply leb_refl; auto.
  now apply swap_order.
Qed.
Lemma upper_both a b :
  Nat.leb a (upper a b)=true /\ Nat.leb b (upper a b)=true.
Proof.
  unfold upper. destruct (Nat.leb a b) eqn:H; split; try apply leb_refl; auto.
  now apply swap_order.
Qed.
Theorem union_covers a b x y i :
  contains a b i = true \/ contains x y i = true ->
  contains (lower a x) (upper b y) i = true.
Proof.
  destruct (lower_both a x) as [L1 L2]. destruct (upper_both b y) as [H1 H2].
  unfold contains, Nat.ltb.
  intros [h|h].
  - destruct (Nat.leb a i) eqn:A, (Nat.leb (S i) b) eqn:B; try discriminate.
    rewrite (leb_chain _ _ _ L1 A), (leb_chain _ _ _ B H1). reflexivity.
  - destruct (Nat.leb x i) eqn:A, (Nat.leb (S i) y) eqn:B; try discriminate.
    rewrite (leb_chain _ _ _ L2 A), (leb_chain _ _ _ B H2). reflexivity.
Qed.
Print Assumptions union_covers.

(* Immediate context on both sides, not merely the directly edited span. *)
Theorem left_neighbour n : predecessor (S n) = n.
Proof. destruct n; reflexivity. Qed.
Theorem right_neighbour n limit :
  Nat.ltb n limit=true -> successor n limit = S n.
Proof.
  intro H. unfold successor. rewrite H.
  clear H. induction n; simpl; [reflexivity| now rewrite IHn].
Qed.
Theorem grid_only height leading :
  grid height leading = true <-> height=true /\ leading=true.
Proof. destruct height,leading; simpl; intuition discriminate. Qed.
Theorem default_alignment prose object authored pref :
  justify prose object authored pref = true <->
  prose=true /\ object=false /\ authored=false /\ pref=true.
Proof. destruct prose,object,authored,pref; simpl; intuition discriminate. Qed.
Theorem object_alignment enabled markdown authored :
  center enabled markdown authored = true <->
    enabled=true /\ (markdown=true \/ authored=false).
Proof. destruct enabled,markdown,authored; simpl; intuition discriminate. Qed.

(* Terminal LF arithmetic for a completed structural owner. The extra
   paragraphs are not the two LF separating the block from prose. *)
Definition fenceFeeds n := 2 + n.
Definition fenceRows n := n - 2.
Theorem terminal_count n : fenceRows (fenceFeeds n) = n.
Proof. destruct n; reflexivity. Qed.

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
Lemma first_closed broken x xs m :
  boundary x = Some m -> ahead boundary m xs = true ->
  scan boundary broken None (x :: xs) =
  row x Opening :: scan boundary broken (Some m) xs.
Proof. intros H N. cbn [scan]. unfold step. now rewrite H,N. Qed.
Theorem distant_dependency broken x ending m xs :
  boundary x = Some m -> closesLine boundary m ending = true ->
  ahead boundary m xs = false ->
  scan boundary broken None (x :: xs) =
     row x ErrorRow :: scan boundary broken None xs /\
  scan boundary broken None (x :: xs ++ [ending]) =
     row x Opening :: scan boundary broken (Some m) (xs ++ [ending]).
Proof.
  intros H E N. split.
  - apply (@unpaired_is_local boundary broken x xs m); assumption.
  - apply first_closed; [assumption|].
    clear N. induction xs as [|y ys IH].
    + simpl. rewrite E. reflexivity.
    + cbn [app ahead]. rewrite IH. destruct (closesLine boundary m y); reflexivity.
Qed.
Theorem physical_reopen ordinary c cuts e actions :
  let s := body (run operation e actions) in
  stableFrame boundary ordinary c e actions =
  openFrame boundary ordinary c (readFile (saveFile boundary ordinary cuts s)).
Proof. apply editor_reopen. Qed.
Print Assumptions physical_reopen.
Print Assumptions distant_dependency.
