(* A grant is a source slice. No formatting or view coordinate occurs in
   this representation. A change may preserve matching edge pieces for
   storage sharing, but the visible output is independent of trimming. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender NativeEdit Native Operations.
Set Implicit Arguments.

(* Store only the changed middle in the persistent spelling. The two
   spellings retain the same prefix and suffix inside the authorized gap. *)
Theorem trimmed_write outsideLeft insideLeft old new insideRight outsideRight :
  splice (outsideLeft ++ insideLeft ++ old ++ insideRight ++ outsideRight)
         (length outsideLeft + length insideLeft) (length old) new =
  outsideLeft ++ (insideLeft ++ new ++ insideRight) ++ outsideRight.
Proof.
  rewrite <- length_app, (app_assoc outsideLeft insideLeft).
  rewrite write_exact, <- !app_assoc. reflexivity.
Qed.

(* The byte sequence after any number of edits is independent of the way
   a common boundary is distributed across their respective grants. *)
Inductive Trimmed :=
| End (tail:Text)
| Gap (preserved a old new b:Text) (rest:Trimmed).
Fixpoint full t :=
  match t with
  | End tail => Tail tail
  | Gap preserve a x y b rest => Change preserve (a++x++b) (a++y++b) (full rest)
  end.
Fixpoint narrow prefix t :=
  match t with
  | End tail => Tail (prefix++tail)
  | Gap preserve a x y b rest => Change (prefix++preserve++a) x y (narrow b rest)
  end.

(* There is only one source assembly primitive. A gap edit and an
   ordinary edit both use the extracted nativeReplace and nativeCommit.
   The separate optimization shortens only the storage change. *)
