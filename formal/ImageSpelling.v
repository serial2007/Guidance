(* One emitted label, two independently implemented boundary searches.
   In particular, an entity is traversed in its serialized spelling. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations SourceLex MathProgram SourceMarkup
 AuthoringProgram ImageLabelProgram ImageLabel ImageNumber
 LocationLoop DelimiterLocation DelimiterTrace DelimiterCuts.

Fixpoint plainLabel (s:Text) : Prop :=
 match s with
 | []=>True
 | c::t=>Nat.eqb c 91=false /\ Nat.eqb c 93=false /\
    Nat.eqb c 92=false /\ Nat.eqb c 10=false /\ plainLabel t end.
Lemma safe_join s t : plainLabel s -> plainLabel t -> plainLabel (s++t).
Proof.
 induction s as [|c s IH];intros H G;[exact G|].
 destruct H as [A [B [C [D E]]]]. cbn [app plainLabel]. auto 6.
Qed.
Lemma safe_unit c : plainLabel (labelUnit c).
Proof.
 unfold labelUnit.
 repeat match goal with
 | |- context [if Nat.eqb c ?d then _ else _] =>
   let E:=fresh "E" in destruct (Nat.eqb c d) eqn:E;
   [repeat split|]
 end.
 cbn [plainLabel]. auto 6.
Qed.
Lemma safe_text s : plainLabel (writeLabel s).
Proof.
 induction s;[exact I|]. apply safe_join;[apply safe_unit|assumption].
Qed.
Lemma safe_digits ds : digits ds -> plainLabel ds.
Proof.
 induction ds as [|d ds IH];intro H;[exact I|].
 destruct H as [U V]. specialize (IH V).
 do 58 (destruct d;[try discriminate;repeat split;exact IH|]). discriminate.
Qed.
Lemma safe_meta sizes cell : validSizes sizes -> plainLabel (metadata cell sizes).
Proof.
 destruct sizes as [[w h]|];[|intros;exact I].
 intros [[_ W] H]. apply safe_join;[destruct cell;repeat split|].
 apply safe_join;[now apply safe_digits|].
 destruct H as [H|[_ H]];[subst;exact I|]. destruct h;[exact I|].
 change (plainLabel (120::n::h)).
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 split;[reflexivity|]. now apply safe_digits.
Qed.

Lemma balanced_step c tail : Nat.eqb c 92=false ->
 SourceLex.balanced 91 93 0 (c::tail)=
 if Nat.eqb c 93 then Some 0 else
  bump 1 (SourceLex.balanced 91 93 (if Nat.eqb c 91 then 1 else 0) tail).
Proof.
 do 93 (destruct c;[intro;try discriminate;reflexivity|]). reflexivity.
Qed.
Lemma reader_close label tail :
 plainLabel label -> SourceLex.balanced 91 93 0 (label++93::tail)=Some (length label).
Proof.
 induction label as [|c label IH];intro H;[reflexivity|].
 destruct H as [A [B [C [_ E]]]]. cbn [app].
 now rewrite balanced_step,A,B,IH by assumption.
Qed.

Lemma scan_prefix s : plainLabel s -> forall st,exposed st ->
 exists final,Prefix Label st s final /\ exposed final.
Proof.
 induction s as [|c rest IH];intros H st U.
 - exists st. split;[constructor|assumption].
 - destruct H as [A [B [C [D E]]]].
   destruct (IH E (state 0 0 false false c)) as [final [T F]];[repeat split|].
   exists final. split;[|exact F]. eapply More;[| |exact T].
   + unfold barrier. rewrite D. reflexivity.
   + destruct U as [X [Y Z]]. unfold readUnit. rewrite X,Y,Z.
     change (closer Label) with 93. change (opener Label) with 91.
     rewrite C,B,A. reflexivity.
Qed.
Lemma cursor_close label tail pos : plainLabel label ->
 close Label pos (91::label++93::tail)=Some (S pos+length label).
Proof.
 intro P. destruct (scan_prefix label P start) as [f [F E]];[repeat split|].
 apply paired. exists label,tail,f. split;[reflexivity|auto].
Qed.

(* The destination, including any optional title, is a separate grammar.
   Its hypothesis says only how the units between parentheses are read.
   No absolute source positions, accepted cut or label appear there. *)
Definition destination t :=
 (exists final,Prefix Target start t final /\ exposed final) /\ linkParts t=true.
Lemma destination_close t rest pos : destination t ->
 close Target pos (40::t++41::rest)=Some (S pos+length t).
Proof.
 intros [[st [P E]] _]. apply paired. exists t,rest,st.
 split;[reflexivity|auto].
Qed.

Lemma exact_tail refs label t rest : destination t ->
 linkTail refs label (40::t++41::rest)=
 Some (S (S (length t)),trim t).
Proof.
 intro H. unfold linkTail. rewrite destination_close by assumption.
 replace (S 0+length t-1) with (length t) by (cbn;now destruct (length t)).
 now rewrite keep_prefix,(proj2 H).
Qed.

Theorem read_wire refs label t rest : plainLabel label -> destination t ->
 readLink refs true (label++93::40::t++41::rest)=
 take (length (imageWire label t)) (imageToken (trim t) label).
Proof.
 intros P D. unfold readLink. rewrite reader_close by assumption.
 rewrite keep_prefix. assert (X:forall xs:Text,skipn (S (length xs)) (xs++93::40::t++41::rest)=40::t++41::rest)
    by (induction xs;[reflexivity|exact IHxs]).
 rewrite X,exact_tail by assumption.
 cbn [andb negb]. f_equal.
 unfold imageWire. cbn [app length]. rewrite !length_app.
 cbn [length]. rewrite length_app. cbn [length]. now rewrite !succ,!zero.
Qed.

Theorem wire_cut label t rest outer pre : plainLabel label -> destination t ->
 let a:=S (S (length pre))+length label in
 let z:=S (S a)+length t in
 let input:=91::label++93::40::t++41::rest in
 close Label (S (length pre)) input=Some a /\
 close Target (S a) (skipn (a-length pre) input)=Some z /\
 complete (shift (length outer) (object (length pre) (S z)))
  ((outer++pre)++33::input) (outer++pre) (imageWire label t) rest.
Proof.
 intros L D a z input. split;[now apply cursor_close|].
 assert (X:a-length pre=S (S (length label))).
 { unfold a. replace (S (S (length pre))+length label) with (length pre+S (S (length label)))
     by now rewrite !succ. apply sub_plus. }
 assert (Y:forall xs:Text,skipn (S (length xs)) (xs++93::40::t++41::rest)=40::t++41::rest).
 { induction xs;[reflexivity|exact IHxs]. }
 split.
 - rewrite X. change (close Target (S a) (skipn (S (length label)) (label++93::40::t++41::rest))=Some z).
   rewrite Y. now apply destination_close.
 - replace (33::input) with (imageWire label t++rest)
     by (unfold input,imageWire;cbn [app];rewrite <-app_assoc;cbn [app];rewrite <-app_assoc;reflexivity).
   replace (S z) with (length pre+length (imageWire label t)).
   + apply translate_and_replace. discriminate.
   + unfold z,a,imageWire. cbn [app length]. rewrite !length_app. cbn [length].
     rewrite length_app. cbn [length]. now rewrite !succ,!zero,!StringEditor.assoc.
Qed.

Require Import ObjectBinding RecoveryTotal RecoveryPath OccurrenceClosure.
(* Observe any Qt values, even if they were wrong. For a destination
   admitted by the target grammar, derive the occurrence from the actual
   wire and from the result of the reader, not from a proposed token. *)
Theorem encoded_occurrence text pure cell axes width height target refs pre post outer rest :
 destination target ->
 let w:=widthFor (negb pure) axes width in let h:=heightFor axes w height in
 let front:=flat_map slice pre in
 exists label path caption,
 let wire:=imageWire label target in
 let step:=readLink refs true (label++93::40::target++41::rest) in
 let t:=tokenAt wire (op step) in let slots:=entries (pre++t::post) 0 in
 let a:=S (S (length front))+length label in
 let z:=S (S a)+length target in
 printAlt text cell pure axes width height=Some label /\
 SourceMarkup.width step=length wire /\
 close Label (S (length front)) (91::label++93::40::target++41::rest)=Some a /\
 close Target (S a) (40::target++41::rest)=Some z /\
 complete (shift (length outer) (object (length front) (S z)))
    ((outer++front)++wire++rest) (outer++front) wire rest /\
 forall observed at_,
 RecoveryTotal.nth (project slots observed) (ordinal pre)=Some (Some at_) <->
 length slots=length observed /\
 RecoveryTotal.nth observed (ordinal pre)=
    Some (Some (key false path text caption false (placement w h [] []))) /\ at_=length front.
Proof.
 intros D w h front.
 destruct (emitted_axes cell (negb pure) axes width height) as [sizes [V [P G]]].
 set (label:=writeAlt text (metadata cell sizes)).
 assert (L:plainLabel label) by (apply safe_join;[apply safe_text|now apply safe_meta]).
 destruct (image_ownership text cell sizes (trim target) (imageWire label target) pre post V)
   as [path [caption O]].
 exists label,path,caption. cbn zeta. rewrite read_wire by assumption.
 split;[unfold printAlt;now rewrite P|]. split;[reflexivity|].
 destruct (wire_cut label target rest outer front L D) as [A [_ B]].
 split;[exact A|]. split;[now apply destination_close|]. split.
 - replace (imageWire label target++rest) with (33::91::label++93::40::target++41::rest)
     by (unfold imageWire;cbn [app];rewrite <-app_assoc;cbn [app];rewrite <-app_assoc;reflexivity).
   exact B.
 - rewrite G in O. exact O.
Qed.
Print Assumptions encoded_occurrence.
