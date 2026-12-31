(* A code field in a table uses the HTML wrapper, not a Markdown fence.
   Decode both parts after stripping the wrapper. Entity-looking input
   must remain text even when another pass would recognize a delimiter. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations SourceMarkup SourceLayers SourceLex
  InlineProgram InlineScope FenceProgram FenceLexer.

Definition singlePass (encode:nat->Text) :=
 forall c rest n,decode (S n) (encode c++rest)=c::decode n rest.
Lemma cell_unit : singlePass encodeCodeUnit.
Proof.
 intros c rest n. do 125 (destruct c as [|c];[reflexivity|]). reflexivity.
Qed.
Lemma name_unit : singlePass quoteUnit.
Proof.
 intros c rest n. do 127 (destruct c as [|c];[reflexivity|]). reflexivity.
Qed.
Lemma every_atom encode : singlePass encode -> forall s,entities (flat_map encode s)=s.
Proof.
 intros read s. unfold entities. generalize (le_n (length (flat_map encode s))).
 generalize (length (flat_map encode s)) at 2 3.
 induction s as [|c t IH];intros [|fuel] H;try reflexivity.
 - cbn [flat_map] in H. destruct (encode c) eqn:E;[|inversion H].
   specialize (read c [] 0). rewrite E in read. discriminate.
 - cbn [flat_map]. rewrite read,IH;[reflexivity|].
   cbn [flat_map] in H. destruct (encode c) as [|x xs] eqn:E.
   + specialize (read c [] 0). rewrite E in read. discriminate.
   + apply le_S_n in H. clear -H. induction xs as [|y ys J];[exact H|].
     apply J. exact (le_S_n _ _ (le_S _ _ H)).
Qed.
Definition readField raw :=
 match codeCell raw with None=>None
 | Some (label,body)=>Some (entities label,entities body) end.
Definition writeField label body := serialized (FenceProgram.token label) (codePayload body).
Theorem field_round_trip lang body :
 readField (writeField lang body)=Some (lang,body).
Proof.
 unfold readField,writeField.
 rewrite (proj1 (every_native_code_field lang body false false)).
 unfold FenceProgram.token,codePayload. now rewrite (every_atom _ name_unit),(every_atom _ cell_unit).
Qed.
Theorem field_unique lang body l t :
 writeField lang body=writeField l t -> lang=l /\ body=t.
Proof.
 intro E. pose proof (field_round_trip lang body) as Q.
 rewrite E,field_round_trip in Q. injection Q. auto.
Qed.
Print Assumptions field_round_trip.
Print Assumptions field_unique.
