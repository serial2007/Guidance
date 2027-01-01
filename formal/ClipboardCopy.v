(* The plain channel slices on logical bounds. The rich copy intersects
   each native run with the selected part of the block. These two
   computations cannot choose different occurrences. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Selection Restriction Damage ScopeBoundaries ClipboardCopyProgram.
Require OwnerPath OwnerReplay PublicProgram PublicSelection PublicClipboard ClipboardDelivery.

Lemma upper a b : (if Nat.ltb b a then a else b)=Nat.max b a.
Proof.
 revert b. induction a;intros [|b];try reflexivity.
 change ((if Nat.ltb b a then S a else S b)=S (Nat.max b a)).
   rewrite <-IHa. now destruct (Nat.ltb _ _).
Qed.
Lemma lower a b : (if Nat.ltb b a then b else a)=Nat.min a b.
Proof.
 revert b. induction a;intros [|b];try reflexivity.
 change ((if Nat.ltb b a then S b else S a)=S (Nat.min a b)).
 rewrite <-IHa. now destruct (Nat.ltb _ _).
Qed.
Theorem one_range lo hi p text :
 copied lo hi p text=PublicProgram.clipped text p lo hi.
Proof. unfold copied. now rewrite upper,lower. Qed.
Theorem copied_run prefix pick suffix p :
 copied (p+length prefix) (p+length prefix+length pick) p
        (prefix++pick++suffix)=pick.
Proof. rewrite one_range. apply PublicClipboard.clip_exact. Qed.
Theorem exact_multiplicity a z x :
 let incoming:=PublicSelection.issued a z x in
 let raw:=copied a z (PublicSelection.pos x) (PublicSelection.value x) in
 PublicProgram.instances incoming=length raw /\
 length (PublicProgram.raw (PublicSelection.asPiece incoming))=length raw /\
 (PublicSelection.image x=false -> PublicProgram.data incoming=raw) /\
 (PublicSelection.image x=true ->PublicSelection.math x=true ->
  PublicProgram.mathSource (PublicSelection.asPiece incoming)=PublicSelection.source x) /\
 PublicProgram.fixed incoming=PublicSelection.mono x.
Proof.
 unfold PublicSelection.issued,PublicSelection.crop. cbv zeta. rewrite one_range.
 cbn [PublicSelection.asPiece PublicSelection.rawOf PublicProgram.picture PublicProgram.tex PublicProgram.data
      PublicProgram.instances PublicProgram.fixed PublicProgram.raw PublicProgram.mathSource].
 destruct (PublicSelection.image x),(PublicSelection.math x);cbn [andb PublicSelection.rawOf PublicProgram.picture PublicProgram.instances PublicProgram.data];try rewrite PublicSelection.extent;
 intuition congruence.
Qed.

Theorem no_header_alias prose literal rich join occupied ordinary :
 borrow prose literal rich join occupied ordinary=true ->
 prose=true /\ literal=false /\ (rich=false \/ join=true \/ occupied=true \/ ordinary=false).
Proof.
 unfold borrow. destruct prose,literal,rich,join,occupied,ordinary;cbn;intuition discriminate.
Qed.
Theorem cell_address r c top left bottom right i j :
 cellAt r c top left bottom right=Some (i,j) ->
 r=top+i /\ c=left+j /\ r<bottom /\ c<right.
Proof.
 unfold cellAt. destruct (andb _ _) eqn:H;[|discriminate]. intro E. injection E as <- <-.
 apply andb_iff in H as [[T B]%andb_iff [L R]%andb_iff].
 split;[symmetry;apply split_order,T|]. split;[symmetry;apply split_order,L|].
 split;apply le_bool;assumption.
Qed.
Theorem no_two_cells r c u v top left bottom right i j :
 cellAt r c top left bottom right=Some (i,j) ->
 cellAt u v top left bottom right=Some (i,j) -> r=u /\ c=v.
Proof.
 intros A B. destruct (cell_address _ _ _ _ _ _ _ _ A) as [X [Y _]].
 destruct (cell_address _ _ _ _ _ _ _ _ B) as [P [Q _]]. split;congruence.
Qed.

(* The Qt export is arbitrary. Only an exact, ordered and exhaustive
   sequence of marker occurrences gets expanded. Expansion processes
   the incoming HTML once. A value containing a marker is still data. *)
Inductive Expansion (number:nat->Text) (last:Text):
 nat->list Text->list (Text*Text)->Text->Prop :=
 | finished i:Expansion number last i [] [] last
 | occurrence i value rest prefix slots out :
    Expansion number last (S i) rest slots out ->
    Expansion number last i (value::rest) ((prefix,number i)::slots) (prefix++value++out).
Theorem exact_order number last i codes slots out :
 substitute OwnerPath.equal number i codes slots last=Some out <->
 Expansion number last i codes slots out.
Proof.
 split.
 - revert i slots out. induction codes as [|h t IH];intros i [|[pre token] xs] out H;try discriminate.
   + injection H as <-. constructor.
   + cbn [substitute] in H. destruct (OwnerPath.equal token (number i)) eqn:E;[|discriminate].
     apply OwnerReplay.equal_iff in E. subst token. destruct (substitute _ _ _ _ _ _) eqn:Q;[|discriminate].
     injection H as <-. constructor. now apply IH.
 - intro E. induction E;[reflexivity|]. cbn [substitute].
   rewrite (proj2 (OwnerReplay.equal_iff _ _) eq_refl),IHE. reflexivity.
Qed.
Print Assumptions exact_multiplicity.
Print Assumptions no_two_cells.
Print Assumptions exact_order.
