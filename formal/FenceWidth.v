(* The actual writer is a left fold over visible code lines. The
   independent specification computes its minimum from the right.
   Measure requirements in excess of the three mandatory units. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Rendering NativeEdit Rank Balance Bridge
               FenceProgram FenceLexer Paste Paths.
Set Implicit Arguments.

Lemma strict_invert i j : Nat.leb (S j) i=negb (Nat.leb i j).
Proof.
  revert j. induction i;intros [|j];try reflexivity. exact (IHi j).
Qed.
Lemma width_once wave width row :
  enclosingWidth wave (3+width) (boundary row) =
  3 + longestCloser (requiredWidth wave row) width.
Proof.
  unfold requiredWidth. destruct (boundary row) as [[t m b]|];[|reflexivity].
  unfold enclosingWidth,Kernel.closes. cbn [bare tilde extra].
  destruct b;[|reflexivity]. destruct (if wave then t else negb t);[|reflexivity].
  unfold longestCloser. cbn [andb]. rewrite strict_invert.
  change ((if Nat.leb width m then S (3+m) else 3+width) =
          3+(if negb (Nat.leb width m) then width else S m)).
  now destruct (Nat.leb width m).
Qed.
Lemma join a b : longestCloser a b=Nat.max a b.
Proof.
  unfold longestCloser. destruct (Nat.leb a b) eqn:L; symmetry.
  - apply max_forward. now apply le_bool.
  - apply max_reverse. apply le_bool. now apply swap_order.
Qed.

Lemma independent a b c : longestCloser a (longestCloser b c) =
                            longestCloser b (longestCloser a c).
Proof.
  rewrite !join. revert b c. induction a;intros [|b] [|c];try reflexivity;
    cbn [Nat.max]; [now rewrite max_comm|now rewrite IHa].
Qed.
Lemma through_rows wave rows a b :
  widthFor wave (longestCloser a b) rows=longestCloser a (widthFor wave b rows).
Proof. induction rows;[reflexivity|]. cbn [widthFor]. now rewrite IHrows,independent. Qed.
Fixpoint enclose wave current rows :=
  match rows with
  | []=>current
  | x::xs=>enclose wave (enclosingWidth wave current (boundary x)) xs
  end.
Theorem native_minimum wave rows : forall m,
  enclose wave (3+m) rows = 3+widthFor wave m rows.
Proof.
  induction rows as [|x xs IH]; intro m;[reflexivity|].
  cbn [widthFor enclose]. now rewrite width_once,IH,through_rows.
Qed.

(* After a local splice it suffices to inspect NEW physical lines at
   the join. The unchanged prefix and suffix cannot demand a wider
   marker. No hypothesis at all about the new payload's syntax. *)

(* A language edit can make a formerly non-bare opener bare. The same
   closing delimiter still follows it, so every earlier lookahead has
   the same answer even in a malformed prefix. This argument needs no
   agreement about orphaned syntax elsewhere in the document. *)

(* Finishing a rich edit forgets the old width. The fold starts at
   exactly three, even for an originally longer, asymmetric pair. *)
