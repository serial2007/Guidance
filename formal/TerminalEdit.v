(* Source sites have a structural order even when offsets compare equal.
   All previously issued writes (including any number of delimiter
   insertions at EOF) precede the new paragraph outside the owner. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Native NativeEdit StringEditor Balance
               Middle FenceProgram FenceLexer.
Set Implicit Arguments.

Require Import CommandProgram.
Lemma nil_tail s : (s:Text)++[]=s.
Proof. induction s;cbn;congruence. Qed.

(* The code in each prior change is untouched and the new run of line
   feeds follows the complete closing marker, including its new units. *)

Require Import Transfer.
(* Saved and lazy history positions are equivalent observations. A plan
   holds the immutable spelling to which its positions belong. Undo never
   interprets an earlier plan at the most recently saved source. *)
Inductive EndPoint :=
| Published (raw:Text)
| Pending (base:Text) (changes:Plan).
Definition exact ep :=
  match ep with Published s=>s | Pending _ p=>after p end.
Definition owned ep :=
  match ep with Published _=>True | Pending s p=>s=before p /\ legal s 0 p end.
Definition resolve ep :=
  match ep with
  | Published s=>Some s
  | Pending s p=>submitAll s 0 p (Some (0,[]))
  end.

Definition move active back forward :=
  nativeTransfer false back forward (fun target=>
     match resolve target with
     | None=>None
     | Some s=>Some (s,Published active)
     end).

Require Import Rank Selection Rendering.

Require Import ReplayProgram.

(* Logical text and source spelling have different offsets. The same
   history record carries the two immutable roots with which its ranges
   were created. If a save has intervened, replay them independently. *)
Definition recoverPair base shown sourcePlan bodyPlan :=
  match submitAll base 0 sourcePlan (Some (0,[])),
        submitAll shown 0 bodyPlan (Some (0,[])) with
  | Some spelling,Some projection=>Some (spelling,projection)
  | _,_=>None
  end.
