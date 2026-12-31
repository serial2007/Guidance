(* A replacement owns its two internal seams. At zero width these are
   one and the same seam. Preserve both independently serialized wings. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations SourceMarkup CodeSpanProgram CodePayload CodeStream.
Set Implicit Arguments.

Definition boundary l r := if joins l r then separator else [].
Definition replacement l middle r :=
 match middle with
 | []=>boundary l r
 | _=>boundary l middle++middle++boundary middle r end.

Lemma around l middle r :
 stitch (stitch l middle) r=l++replacement l middle r++r.
Proof.
 destruct middle as [|x xs].
 - rewrite stitch_nil. unfold stitch,replacement,boundary. now destruct (joins l r).
 - assert (N:x::xs<>[]) by discriminate.
   assert (T:ends (stitch l (x::xs))=ends (x::xs)).
   { unfold stitch. destruct (joins _ _);[rewrite tail_append|];try apply tail_append;
     try assumption;discriminate. }
   unfold stitch at 1. rewrite join_edges,T.
   unfold stitch,replacement,boundary. rewrite !join_edges.
   destruct (ends l),(begins (x::xs)),(ends (x::xs)),(begins r);
     cbn [andb];repeat rewrite <-app_assoc;reflexivity.
Qed.

Definition serialized xs := writeFrom [] xs.
Lemma append_parts xs ys :
 serialized (xs++ys)=stitch (serialized xs) (serialized ys).
Proof.
 assert (J:forall l,writeFrom l (xs++ys)=writeFrom (writeFrom l xs) ys).
 { induction xs;intro l;[reflexivity|]. apply IHxs. }
 unfold serialized. rewrite J,(left_writer ys (writeFrom [] xs)),(left_writer ys []).
 reflexivity.
Qed.
Lemma three l part r :
 serialized (l++part++r)=
 serialized l++replacement (serialized l) (serialized part) (serialized r)++serialized r.
Proof. now rewrite app_assoc,!append_parts,around. Qed.

Theorem replace_interval refs l old r inserted :
 let a:=serialized l in let b:=serialized r in
 let before:=serialized (l++old++r) in
 let was:=replacement a (serialized old) b in
 let put:=replacement a (serialized inserted) b in
 let after:=splice before (length a) (length was) put in
 selected before (length a) (length was)=was /\
 after=a++put++b /\
 decodeSequence refs after=map logical (l++inserted++r) /\
 splice after (length a) (length put) was=before /\
 decodeSequence refs (splice after (length a) (length put) was)=map logical (l++old++r).
Proof.
 cbn zeta. rewrite (three l old r),!write_exact.
 split;[apply copy_exact|]. split;[reflexivity|]. rewrite <-!three.
 split;[apply complete_stream|]. split;[reflexivity|apply complete_stream].
Qed.

Theorem deletion_boundary more text other data :
 replacement (encode (Snippet more text)) [] (encode (Snippet other data))=separator.
Proof.
 unfold replacement,boundary. rewrite join_edges. cbn [encode]. rewrite code_end.
 unfold writeCode,fence. now destruct (SourceLex.any _ _).
Qed.
Print Assumptions replace_interval.
Print Assumptions deletion_boundary.
