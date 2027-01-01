(* The three fields are framed independently. An authored tooltip may
   itself contain the entire rotation grammar, entity-looking text,
   arbitrary percent escapes or a closing image delimiter. *)
From Corelib Require Import Lists.ListDef.
Require CodeStream NativeRank.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Restriction ScopeBoundaries SourceLex SourceMarkup InlineProgram InlineScope
 ImageLabelProgram ImageLabel ImageNumber AttributeNumber LinkWireProgram
 AttributeCodec TargetCodec RotationProgram.
Set Implicit Arguments.
Local Set Warnings "-abstract-large-number".
Lemma single c s n:unquote (S n) (spell c++s)=c::unquote n s.
Proof. do 60 (destruct c;[reflexivity|]). reflexivity. Qed.
Lemma character c:spell c<>[].
Proof. unfold spell. repeat match goal with |- context [if ?b then _ else _]=>destruct b end;discriminate. Qed.
Lemma inverse s:decode (quote s)=s.
Proof.
 assert (G:forall t fuel,length (quote t)<=fuel -> unquote fuel (quote t)=t).
 { induction t as [|c t IH];intros [|n] H;try reflexivity.
   - change (length (spell c++quote t)<=0) in H. destruct (spell c) eqn:E.
     + exfalso. exact (character _ E).
     + inversion H.
   - change (unquote (S n) (spell c++quote t)=c::t). rewrite single.
     f_equal. apply IH. change (length (spell c++quote t)<=S n) in H.
     apply (@CodeStream.remaining _ _ n (character c) H). }
 apply G,le_n.
Qed.
Lemma no_split s:any (Nat.eqb 59) (quote s)=false.
Proof.
 induction s as [|c t IH];[reflexivity|]. unfold quote in *.
 cbn [flat_map]. do 60 (destruct c;[exact IH|]). exact IH.
Qed.
Lemma stop s t:any (Nat.eqb 59) s=false ->
 dropWhile (fun c=>negb (Nat.eqb c 59)) (s++59::t)=59::t.
Proof.
 induction s as [|c s IH];[reflexivity|]. cbn [any app dropWhile].
 destruct (Nat.eqb 59 c) eqn:E;[discriminate|]. destruct (Nat.eqb c 59) eqn:D;[|exact IH].
 apply eqb_true in D. subst. discriminate.
Qed.
Lemma boundary s t:any (Nat.eqb 59) s=false ->
 splitField (s++59::t)=(s,59::t).
Proof.
 intro H. unfold splitField,prefixWhile. now rewrite (stop _ _ H),length_app,cancel_end,keep_prefix.
Qed.
Theorem split_exact number title ref : any (Nat.eqb 59) number=false ->
 parseFields (record number title ref)=Some (number,title,ref).
Proof.
 intro N. unfold parseFields,record. rewrite consume_prefix.
 assert (R:forall body,splitField (number++caption++body)=(number,caption++body)).
 { intro v. apply boundary,N. }
 assert (A:forall raw,splitField (number++original++raw)=(number,original++raw)).
 { intro v. apply boundary,N. }
 destruct title as [|c t].
 - change (isEmpty (@nil nat)) with true. cbn beta iota. replace ([]++original++quote ref) with (original++quote ref) by reflexivity. rewrite A.
   change (stripStart caption (original++quote ref)) with (@None Text).
   cbn beta iota. now rewrite consume_prefix,no_split,inverse.
 - change (isEmpty (c::t)) with false. cbn beta iota. rewrite <-!app_assoc,R. cbn beta iota. rewrite consume_prefix. cbn beta iota.
   assert (E:splitField (quote (c::t)++original++quote ref)=(quote (c::t),original++quote ref))
     by (apply boundary,no_split).
   rewrite E. cbn beta iota. now rewrite consume_prefix,no_split,!inverse.
Qed.
Lemma no_equals_digits ds rest : digits ds -> any (Nat.eqb 61) rest=false ->
 any (Nat.eqb 61) (ds++rest)=false.
Proof.
 induction ds as [|d ds IH];[auto|]. intros [D T] R.
 cbn [app any]. destruct (Nat.eqb 61 d) eqn:K;[apply eqb_true in K;subst;discriminate|now apply IH].
Qed.
Lemma literal_title title : any (Nat.eqb 61) (attribute true false title)=false.
Proof.
 induction title as [|c t IH];[reflexivity|]. unfold attribute in *. cbn [flat_map].
 unfold attrUnit at 1. destruct (quoteAttribute _ _ _) eqn:E.
 - destruct (quoted_atom c true false E) as [ds [P [D _]]].
   rewrite P. cbn [app]. rewrite <-app_assoc.
   change (any (Nat.eqb 61) (ds++59::flat_map (attrUnit true false) t)=false).
   apply no_equals_digits;[exact D|exact IH].
 - cbn [app any]. destruct (Nat.eqb 61 c) eqn:C;[apply eqb_true in C;subst;discriminate|exact IH].
Qed.
Lemma claimed p name rest:stripStart p name=Some rest ->name=p++rest.
Proof.
 revert name. induction p as [|c p IH];intros name H;[now injection H|].
 destruct name as [|x t];[discriminate|]. cbn [stripStart] in H.
 destruct (Nat.eqb c x) eqn:C;[|discriminate]. apply eqb_true in C. now rewrite C,(IH _ H).
Qed.
Theorem ordinary_title title : starts prefix (attribute true false title)=false.
Proof.
 unfold starts. destruct (stripStart _ _) eqn:E;[|reflexivity].
 pose proof (literal_title title) as N. rewrite (@claimed _ _ _ E) in N. discriminate.
Qed.
Theorem generated_title number title ref :
 starts prefix (attribute true true (record number title ref))=true.
Proof. reflexivity. Qed.
Theorem object_with_metadata alt cell axes w h path number title ref :
 any (Nat.eqb 59) number=false ->
 let wireTitle:=record number title ref in
 let width:=widthFor true axes w in let height:=heightFor axes width h in
 exists label sizes,
 printAlt alt cell false axes w h=Some label /\
 geometry sizes=RecoveryPath.placement width height [] [] /\
 (forall refs prior rest,
 let raw:=imageWire label (linkTarget path wireTitle true) in
 nextToken refs prior (raw++rest)=take (length raw) (Picture path alt (attributesFor sizes wireTitle))) /\
 parseFields (entities (attribute true true wireTitle))=Some (number,title,ref).
Proof.
 intros D z x y. destruct (image_round_trip alt cell false axes w h path z true) as [l [s [P [Q W]]]].
 exists l,s. split;[exact P|]. split;[exact Q|]. split;[exact W|].
 rewrite attribute_round_trip. now apply split_exact.
Qed.
Theorem physical_size observed :
 pixels observed=0 \/ pixel (pixels observed).
Proof.
 destruct observed as [|n h];[now left|right]. cbn [pixels].
 destruct (Nat.leb _ _);[split;apply le_bool;reflexivity|].
 unfold rounded. destruct (Nat.ltb _ _);[apply normal_pixel|split;apply le_bool;reflexivity].
Qed.
Theorem observed_bin n half : n<8192 ->
 pixels (Positive n half)=bounded (if half then n+1 else n).
Proof.
 intro L. cbn [pixels]. apply le_bool in L. change (Nat.ltb n 8192=true) in L.
 unfold rounded. rewrite L. now rewrite (NativeRank.earlier_bound _ _ L).
Qed.
Print Assumptions object_with_metadata.
Print Assumptions ordinary_title.
Print Assumptions observed_bin.
