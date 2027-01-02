(* Higher-order calls. An argument is not an editing instruction. A caller
   may read the state, branch, invoke multiple primitives, and consult their
   results before choosing another operation. A callback may intervene at
   any such boundary. The syntax is well founded, not bounded by a test. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Operations Rendering Schedule StringEditor NativeEdit
               Damage DirectUpdate.
Set Implicit Arguments.

Inductive program : Type :=
| Return
| Observe (next:Config -> Document -> program)
| Submit (op:Input) (rest:program)
| Callback (ticket:nat) (area:Region) (rest:program).

(* The reference interpreter contains no cache, callback or paint state. *)
Fixpoint meaning limit c d f : Config*Document :=
  match f with
  | Return => (c,d)
  | Observe k => meaning limit c d (k c d)
  | Submit i rest => meaning limit (environment i) (send limit d (action i)) rest
  | Callback _ _ rest => meaning limit c d rest
  end.

(* ghostDirty is the outstanding coverage obligation for a single arbitrary
   position. Derive it from issued damage and actual accepted deliveries.
   Never assume that an update request is already on screen. ghostWritten
   records the union of writes since the beginning of the observation. *)
Record Buffer := buffer {
  conditions : Config; live : Machine; version : nat;
  pixel : Pixel; ghostDirty : bool; ghostWritten : bool
}.
Definition reads s := (conditions s,logic (live s)).
Definition target broken s p :=
  reference (F broken (conditions s) (logic (live s))) p.
Definition accurate broken p s :=
  invariant broken (conditions s) (live s) /\
  (ghostDirty s=false -> pixel s=target broken s p).
Definition enqueue broken limit p s i :=
  let next:=process broken (conditions s) limit (live s) i in
  let region:=request (narrow i) (fixedWidth i) (projection (live s)) (projection next) in
  buffer (environment i) next (S (version s)) (pixel s)
         (orb (ghostDirty s) (written region (additional i) p)) (ghostWritten s).
Definition receive p s issued area :=
  if admit (Nat.eqb (version s) issued) true (coversPixel area p)
  then buffer (conditions s) (live s) (version s)
              (overdraw (projection (live s)) p []) false true
  else s.
Fixpoint runCall broken limit p s f :=
  match f with
  | Return => s
  | Observe k => runCall broken limit p s (k (conditions s) (logic (live s)))
  | Submit i rest => runCall broken limit p (enqueue broken limit p s i) rest
  | Callback v r rest => runCall broken limit p (receive p s v r) rest
  end.

(* A single callback is allowed to be stale, absent or too small. There
   is no delivery assumption in this induction. A second input can arrive
   before ANY part of the first request was painted. *)

(* Instantiation at any typed entry e and raw argument a. The preceding
   induction also applies to executions stopped at any publication.
   Outstanding damage is carried even across skipped frames. *)
Definition referenceAt broken p (cd:Config*Document) :=
  reference (F broken (fst cd) (snd cd)) p.

(* Observe an entire public call starting at a published screen. Its
   pending paint events need not be adjacent, or in submission order. *)
Definition startAt broken c d p stamp :=
  buffer c (initial broken c d) stamp (reference (F broken c d) p) false false.

(* The last delivery need only include a point if it is still dirty.
   It can be a different partial event for each point. No requirement
   to send an extra, whole-window paint or to drain obsolete requests. *)
Definition finish p s area := receive p s (version s) area.

(* A physical commit consumes the current selection. The specification
   below is concatenation of strings, not a second call to an interpreter.
   It includes replacement of a reversed selection, an empty insertion,
   arbitrary prior composition and an arbitrary post-edit environment. *)
Definition submitHere v c local width extra :=
  Submit (input (CommitText v) c local width extra) Return.
Definition exactEnd d (l r:Text) v :=
  snapshot (asString (l++units v++r))
    (attention (length l+size v) (length l+size v) (attributes (attentionAt d))).
Definition exactCommit d l r v :=
  document (exactEnd d l r v) (currentEnd d::undoStack d) [] (clip d) None.
