(* Public source calls update row candidates before resolving a mate. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Rendering StringEditor NativeEdit
  Rank FenceLookup RankProgram NativeRank Balance DirectUpdate Native
  RankSplice RowIntervals RetainedRows.
Set Implicit Arguments.

(* No accepted-patch premise. Derive each slice from the same arbitrary
   signed endpoints that reach the source builder. The editable length
   excludes the virtual separator. The row limit includes it. *)
Definition cutIndex predicate limit d tree sel payload :=
  let src:=units (source d) in
  match bounds (source d) sel with
  | None => Some tree
  | Some (pos,n) =>
    if writable limit (source d) pos n payload then
      retainedIndex predicate (S limit) tree (firstn pos src) (selected src pos n)
                    (units payload) (skipn (pos+n) src)
    else Some tree
  end.

Lemma decompose_at (s:Text) a n :
  s=firstn a s++selected s a n++skipn (a+n) s.
Proof.
  unfold selected.
  assert (Z:forall (s:Text) a,skipn (a+n) s=skipn n (skipn a s)).
  { intros t. induction t as [|x xs IH];intros [|k];[reflexivity|destruct n;reflexivity|reflexivity|].
    exact (IH k). }
  now rewrite Z,!take_drop.
Qed.
Lemma asString_app (p q:Text) :
  units (asString (p++q))=units (asString p)++units (asString q).
Proof.
  induction p as [|a p IH];[reflexivity|].
  change (unit (decodeUnit a)::units (asString (p++q))=unit (decodeUnit a)::units (asString p)++units (asString q)).
  now rewrite IH.
Qed.
Lemma valid_splice s a n v :
  units (spliceString s a n v)=firstn a (units s)++units v++skipn (a+n) (units s).
Proof.
  assert (L:forall s k, units (asString (firstn k (units s)))=firstn k (units s)).
  { intro t. induction t as [|ch rest IH];intros [|k];try reflexivity.
    change (unit (decodeUnit (unit ch))::units (asString (firstn k (units rest)))=
            unit ch::firstn k (units rest)). now rewrite roundtrip_unit,IH. }
  assert (R:forall s k, units (asString (skipn k (units s)))=skipn k (units s)).
  { intro t. induction t as [|ch rest IH];intros [|k];try reflexivity.
    - cbn [skipn]. now rewrite exact_string.
    - exact (IH k). }
  unfold spliceString,splice. now rewrite !asString_app,L,R,exact_string.
Qed.

Fixpoint locateFlags (xs:list bool) base low :=
  match xs with
  | [] => None
  | b::rest =>
    if andb b (Nat.leb low base) then Some base else locateFlags rest (S base) low
  end.

Definition hitAtOrAfter (m:Marker) (xs:list Text) base low :=
  locateFlags (map (closesLine boundary m) xs) base low.

Definition earliest (m:Marker) low (tail:list Text) answer :=
  match answer with
  | None=>ahead boundary m tail=false
  | Some rank=>
    exists pre endLine rest, tail=pre++endLine::rest /\ rank=low+length pre /\
      ahead boundary m pre=false /\ closesLine boundary m endLine=true
  end.
