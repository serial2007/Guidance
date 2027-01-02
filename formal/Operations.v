(* Kernel is generated from production C++ by check.py. No test inputs. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel.
Set Implicit Arguments.

(* Checked refinement of the nonnegative coordinates at the C++ boundary.
   last-pos is evaluated on the C++ path only after pos<=last. *)
Lemma le_plus n m : Nat.leb n (n+m) = true.
Proof. induction n; simpl; auto. Qed.
Lemma sub_plus n m : Nat.sub (n+m) n = m.
Proof. induction n; [destruct m; reflexivity|exact IHn]. Qed.
Theorem grant_inside a b p n : permits a b p n = true ->
  Nat.leb a p = true /\ Nat.leb p b = true /\ Nat.leb n (b-p) = true.
Proof.
  unfold permits. destruct (Nat.leb a p), (Nat.leb p b), (Nat.leb n (b-p));
    simpl; try discriminate; auto.
Qed.
Theorem grant_whole a n : permits a (a+n) a n = true.
Proof.
  unfold permits. rewrite le_plus, sub_plus.
  assert (refl : forall i, Nat.leb i i = true) by (induction i; simpl; auto).
  now rewrite !refl.
Qed.

Theorem close_equivalence a b :
  Kernel.closes (bare b)
    (if tilde a then tilde b else negb (tilde b)) (extra a) (extra b)
  = EditRender.closes a b.
Proof. unfold Kernel.closes, EditRender.closes. destruct (bare b); reflexivity. Qed.

(* All positions below refer to the pre-edit source. UI hit testing and
   conversion of IME replacement positions must establish this condition.
   One replacement also covers a zero-width insert and a deletion. *)
Record Grant := grant { lo:nat; hi:nat }.
Record Patch := patch { owner:Grant; pos:nat; count:nat; input:Text }.
Definition applyPatch s p :=
  if andb (Nat.leb (hi (owner p)) (length s))
          (permits (lo (owner p)) (hi (owner p)) (pos p) (count p))
  then splice s (pos p) (count p) (input p) else s.

(* Internal transitions after the public string operation is decoded.
   No action labels: only the effects on the current stream and history
   determine the observable result. *)
Inductive Operation :=
| Modify (p : Patch)
| Group (p : Plan)
| Copy (start size : nat)
| Cut (p : Patch)
| Paste (p : Patch)
| Compose (buffer : Text)
| Cancel | Leave | Undo | Redo | Save | ViewChange
| Load (file : Text) | Reload (file : Text).
Record Editor := editor { journal:History; clipboard:Text; pending:option Text }.
Definition body e := now (journal e).
Definition submit e p := editor (push (journal e) (applyPatch (body e) p)) (clipboard e) None.
Definition withInput p v := patch (owner p) (pos p) (count p) v.
Fixpoint same (s t : Text) : bool :=
  match s,t with
  | [],[] => true | x::xs,y::ys => andb (Nat.eqb x y) (same xs ys)
  | _,_ => false
  end.
Definition operation (e : Editor) (op : Operation) :=
  let h := journal e in let clip := clipboard e in
  match op with
  | Modify p => submit e p
  | Group p => if same (before p) (body e)
                 then editor (push h (execute p (body e))) clip None else e
  | Copy a n =>
      (* The clipboard value here is the source flavor. A mixed selection
         additionally needs the external serializer's object payloads. *)
      editor h (selected (body e) a n) (pending e)
  | Cut p => editor (push h (applyPatch (body e) (withInput p [])))
                    (selected (body e) (pos p) (count p)) None
  | Paste p => submit e (withInput p clip)
  | Compose x => editor h clip (Some x)
  | Cancel | Leave => editor h clip None
  | Undo => editor (undo h) clip None
  | Redo => editor (redo h) clip None
  | Save | ViewChange => e
  | Load file => editor (history [] file []) clip None
  | Reload file => editor (push h file) clip None
  end.
