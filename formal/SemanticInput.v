(* Admission at the LF-normalized source index. Negative signed values
   are None, independently of their magnitude. The original need not be
   well formed. The UTF-16 check in this adapter concerns only NEW units. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Native Kernel Operations Rendering StringEditor NativeEdit Selection Restriction Rank FenceLookup RankProgram NativeRank Balance Bridge RowIntervals RetainedRows Edges AddressProgram.
Set Implicit Arguments.

Definition leftUnit (s:Text) := get s (length s-1).
Definition rightUnit (s:Text) := get s 0.
Lemma get_after a b n : get (a++b) (length a+n)=get b n.
Proof.
  unfold get. induction a as [|x xs IH];[reflexivity|].
  cbn [app length Nat.add skipn]. apply IH.
Qed.

Lemma earlier_unit p (s:Text) z : p<length s -> get (s++z) p=get s p.
Proof. revert s. induction p; intros [|u us] K;try inversion K;try reflexivity; apply IHp;now apply le_S_n. Qed.

Require Import Reload SourceRows IndexedRows DirectUpdate RankSplice.
Definition atCut s a :=
  let l:=firstn a s in let r:=skipn a s in
  cutsPair (snd (startAt l)++headRow (split r)) (length (snd (startAt l))).

Definition fitInput v := andb (negb (includesCR v)) (scalarInput v).
Definition admit limit raw a n v :=
  andb (inRange limit (length raw) (Some a) (Some n) v)
       (negb (orb (atCut raw a) (atCut raw (a+n)))).

(* Explicitly separate the public call from internal preconditions.
   Out-of-bounds or malformed arguments do not consume the next step.
   Equal input can retain the physical root, independent of its contents. *)
(* Quantify over observations of the same row surgery. Each must
   independently establish the complete local-installation lemma. *)
Section ObserveIndex.
Context {Tag Representation:Type}.
Variable describesIndex : Tag->Text->Representation->Prop.
Variable updateIndex : Tag->nat->Representation->Text->Text->Text->Text->option Representation.
Hypothesis update_exact : forall pred limit t l old v r,
  describesIndex pred (l++old++r) t ->
  S (length (l++old++r))<=limit -> S (length (l++v++r))<=limit ->
  exists u,updateIndex pred limit t l old v r=Some u /\
           describesIndex pred (l++v++r) u.

Definition addressed pred limit d sel v tree :=
  let s:=units (source d) in
  match bounds (source d) sel with
  | None=>Some tree
  | Some (a,n)=>
    if admit limit s a n (units v) then
      if sameText (selected s a n) (units v) then Some tree else
      updateIndex pred (S limit) tree (firstn a s) (selected s a n) (units v) (skipn (a+n) s)
    else Some tree
  end.
Definition respond limit d sel v :=
  if fitInput (units v) then issue limit d sel v else d.
Definition ready pred limit d tree :=
  describesIndex pred (units (source d)) tree /\ size (source d)<=limit /\ includesCR (units (source d))=false.

(* Adaptive choices can depend on the complete document after each
   intermediate call. Prefixes ending in a rejected call are included. *)
Inductive Actions :=
| Done
| Raw (sel:Selection) (payload:string) (next:Document->Actions).
Fixpoint result limit d actions :=
  match actions with
  | Done=>d
  | Raw sel value k=>let after:=respond limit d sel value in result limit after (k after)
  end.
Fixpoint applyIndex pred limit d tree actions :=
  match actions with
  | Done=>Some tree
  | Raw sel value k=>
    match addressed pred limit d sel value tree with
    | None=>None
    | Some t=>let after:=respond limit d sel value in applyIndex pred limit after t (k after)
    end
  end.

End ObserveIndex.
