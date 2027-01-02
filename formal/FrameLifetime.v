(* A candidate frame is private during measurement. It owns no display
   position until the second observation has returned. Queries and both
   painting passes may synchronously re-enter any editing action. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel FrameProgram EditRender NativeEdit DirectUpdate Damage Functions.
Set Implicit Arguments.

Record Probe := probe {
  pendingBefore : bool; alive : bool; attached : bool; pendingAfter : bool;
  resident : bool; measurements : bool
}.
Definition usable v := ready (pendingBefore v) (alive v) (attached v)
                             (pendingAfter v) (resident v) (measurements v).
Definition eligible v :=
  pendingBefore v=true /\ alive v=true /\ attached v=true /\
  pendingAfter v=true /\ resident v=false /\ measurements v=true.

(* The no-key fast path has no external visibility callbacks. *)
Definition admitFrame before after keys (checkedToEnd stillOurs:bool) :=
  if usable before then
    match (keys:list nat) with
    | [] => usable after
    | _::_ => if checkedToEnd then canPrune (usable after) stillOurs else false
    end
  else false.

(* Identity of the immutable allocation is distinct from equal geometry.
   Even a return to identical coordinates does not restore a revoked pin. *)
Record Observation := query {
  entered : option nat; compatible : bool; departed : option nat
}.
Definition stillCurrent owner q :=
  let check observed :=
    match observed with Some n=>(true,Nat.eqb owner n) | None=>(false,false) end in
  let before:=check (entered q) in let after:=check (departed q) in
  currentFrame (fst before) (snd before) (compatible q) (fst after) (snd after).
Definition matches owner q :=
  entered q=Some owner /\ compatible q=true /\ departed q=Some owner.

(* A new allocation can be made for the very same logical revision.
   Observe allocation identity independently from the document stamp. *)
Definition inspected owner before middle last :=
  paint (stillCurrent owner before) (stillCurrent owner middle)
        (stillCurrent owner last) true.

(* The interrupted prefix may have left arbitrary ink. Queuing another
   update does not itself fix that ink. Track its whole outstanding debt. *)
Definition retry (s:Buffer) (value:Pixel) (wrote:bool) :=
  buffer (conditions s) (live s) (version s)
         (if wrote then value else pixel s) true (orb wrote (ghostWritten s)).
Record Attempt := attempt {
  owner:nat; entering:Observation; during:Observation;
  leaving:Observation; clip:Region; partialWrites:Region; torn:Pixel
}.
Definition phases e :=
  inspected (owner e) (entering e) (during e) (leaving e).
Definition renderStep p s e :=
  match phases e with
  | (FrameProgram.Body::Overlay::[]) => finish p s (clip e)
  | [Refresh] => retry s (torn e) false
  | _ => retry s (torn e) (andb (coversPixel (clip e) p) (coversPixel (partialWrites e) p))
  end.

Definition stepLaw broken p s t :=
  reads t=reads s /\ accurate broken p t /\
  (ghostWritten t=false -> ghostWritten s=false /\ pixel t=pixel s).

(* Linearize all calls that completed up to the final guard, including
   edits inside a paint pass. One more outer pass can then finish, fail
   before issuing any draw, or leave a partially drawn surface. *)
Inductive Work := Action (a:program) | Pass (e:Attempt).
Definition advance broken limit p s w :=
  match w with
  | Action f => runCall broken limit p s f
  | Pass e => renderStep p s e
  end.
Fixpoint screenAfter broken limit p s work :=
  match work with
  | []=>s
  | w::rest=>screenAfter broken limit p (advance broken limit p s w) rest
  end.
Fixpoint specAfter limit cd work :=
  match work with
  | []=>cd
  | Action f::rest=>specAfter limit (meaning limit (fst cd) (snd cd) f) rest
  | Pass _::rest=>specAfter limit cd rest
  end.

(* A successful pass in the absence of further invalidations. The area
   may be smaller than the viewport. No redraw required for a point
   whose underlying content and all intermediate draws stayed current. *)
Definition stable id region :=
  let sample:=query (Some id) true (Some id) in
  attempt id sample sample sample region Damage.Empty [].
