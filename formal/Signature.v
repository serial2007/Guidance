(* The file signature and the first encoded character can have identical
   bytes. A decoder consumes at most one signature. Keep this proof at
   the byte boundary, independently of how the payload was encoded. *)
From Corelib Require Import Init.Byte Lists.ListDef.
Require Import EditRender.
Require Import ByteProgram.
Definition strip (b:list byte) :=
  match b with xef::xbb::xbf::rest=>rest | _=>b end.
Theorem header_bytes : signature=xef::xbb::xbf::[].
Proof. reflexivity. Qed.
Lemma no_prefix b : signed b=false -> strip b=b.
Proof.
  destruct b as [|x [|y [|z rest]]].
  - reflexivity.
  - destruct x;reflexivity.
  - destruct x;try reflexivity. destruct y;reflexivity.
  - destruct x;try reflexivity. destruct y;try reflexivity.
    destruct z;try reflexivity;discriminate.
Qed.
Theorem round_trip requested b : strip (protect requested b)=b.
Proof.
  unfold protect. destruct requested;[reflexivity|].
  destruct (signed b) eqn:S;[reflexivity|now apply no_prefix].
Qed.
Theorem original_bytes b : protect (signed b) (strip b)=b.
Proof.
  destruct (signed b) eqn:H.
  - unfold protect. cbn [orb].
    destruct b as [|x [|y [|z rest]]];try discriminate;
      destruct x;try discriminate;destruct y;try discriminate;destruct z;try discriminate;
      reflexivity.
  - rewrite (no_prefix _ H). unfold protect. now rewrite H.
Qed.
Theorem payload_kept requested l middle r :
  exists header, protect requested (l++middle++r)=header++l++middle++r.
Proof.
  unfold protect. destruct (orb _ _);[exists signature|exists []];reflexivity.
Qed.
Print Assumptions round_trip.
Print Assumptions original_bytes.
Print Assumptions payload_kept.
