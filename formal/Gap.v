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
Theorem share_preserves t : forall prefix,
   before (narrow prefix t) = prefix ++ before (full t) /\
   after (narrow prefix t) = prefix ++ after (full t).
Proof.
  induction t as [t|keep a x y b q IH]; intro prefix; [split; reflexivity|].
  cbn [before after narrow full]. destruct (IH b) as [L R].
  rewrite L,R,<- !app_assoc. split; reflexivity.
Qed.
Theorem shared_root_agrees t :
  execute (narrow [] t) (before (full t)) = execute (full t) (before (full t)).
Proof.
  destruct (share_preserves t []) as [L R]. cbn [app] in L,R.
  rewrite batch_preserves_unowned, <- L, batch_preserves_unowned. exact R.
Qed.
Print Assumptions trimmed_write.
Print Assumptions shared_root_agrees.

(* The two primitive instructions are extracted from GapWriter::append
   and ::finish. The immutable source is passed unchanged to each one. *)
Fixpoint writeOwned src (p:Plan) base cursor out :=
  match p with
  | Tail _ => nativeFinish src cursor out
  | Change keep old value rest =>
    let a := base + length keep in
    let z := a + length old in
    let '(next,written) := nativeGap src cursor a z out value in
    writeOwned src rest z next written
  end.
Theorem gap_written p : forall prefix out,
  writeOwned (prefix++before p) p (length prefix) (length prefix) out =
  out++after p.
Proof.
  induction p as [t|k x v rest IH]; intros prefix out.
  - cbn [writeOwned before after]. unfold nativeFinish. now rewrite drop_prefix.
  - cbn [writeOwned before after]. unfold nativeGap.
    rewrite sub_plus,drop_prefix,keep_prefix.
    specialize (IH ((prefix++k)++x) ((out++k)++v)).
    rewrite !length_app, <- !app_assoc in IH.
    rewrite <- !app_assoc. exact IH.
Qed.
Theorem native_writers_agree p :
  legal (before p) 0 p ->
  submitAll (before p) 0 p (Some (0,[])) =
  Some (writeOwned (before p) p 0 0 []).
Proof.
  intro L. rewrite (native_all_edits p L).
  f_equal. symmetry. exact (gap_written p [] []).
Qed.
Theorem native_gap_and_spelling t :
  writeOwned (before (full t)) (full t) 0 0 [] =
  execute (narrow [] t) (before (full t)).
Proof.
  rewrite shared_root_agrees, batch_preserves_unowned.
  exact (gap_written (full t) [] []).
Qed.
Print Assumptions native_writers_agree.
Print Assumptions native_gap_and_spelling.
