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

Require Import ObjectBinding RecoveryTotal RecoveryPath OccurrenceClosure.
(* Observe any Qt values, even if they were wrong. For a destination
   admitted by the target grammar, derive the occurrence from the actual
   wire and from the result of the reader, not from a proposed token. *)
