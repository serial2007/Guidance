(* The body has distinct fields. The file is one string. The row reader
   is the rawFields/gridChoice projection of SourceFormat::tableCells. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations MathKernel MathProgram MathScope
               ScopeProgram ScopeNative Scopes.
Set Implicit Arguments.

(* Preservation of outside units does NOT entail preservation of
   field boundaries. Even an empty insertion grant can introduce a pipe.
   A solitary dollar puts the left field in repair mode. No candidate
   in either cell is a complete formula or a code span. *)
Definition twoFields (first second:Text) :=
  124::packFields (first::second::[]).
Definition unprotected (s:Text) :=
  let raw:=rawFields 0 1 1 (skipn 1 s) in gridChoice 2 raw raw raw false.
Theorem plain_splice_changes_arity :
  let s:=twoFields [36] [97] in
  let result:=fieldEdit s 1 1 0 0 [124] in
  result=twoFields (36::124::[]) [97] /\
  length (unprotected s)=2 /\ length (unprotected result)=3 /\
  skipn 3 result=skipn 2 s.
Proof. repeat split. Qed.

(* An unpaired slash at the right edge has the reverse effect: it
   consumes the separator. Neither phenomenon requires malformed UTF-16,
   inaccurate geometry or an external renderer. *)
Theorem slash_collapses_arity :
  let s:=twoFields [36] [97] in
  let result:=fieldEdit s 1 1 0 0 [92] in
  length (unprotected s)=2 /\ length (unprotected result)=1 /\
  skipn 3 result=skipn 2 s.
Proof. repeat split. Qed.
Print Assumptions plain_splice_changes_arity.
Print Assumptions slash_collapses_arity.
Require Import FieldProgram.
(* Derive safety from the actual quote predicates. The induction is by
   logical units; a slash followed by a non-reserved character consumes
   two units in the wire grammar. *)
Lemma encode_reserved x t : (x=124 \/ x=38) ->
  encode (x::t)=92::x::encode t.
Proof. intros [-> | ->];reflexivity. Qed.
Lemma ordinary_emit x xs : reserved x=false -> Nat.eqb x LF=false ->
  encode (x::xs)=x::encode xs.
Proof.
  unfold reserved. intros H L. cbn [encode]. unfold quote.
  destruct (Nat.eqb x 92),(Nat.eqb x 124),(Nat.eqb x 38);try discriminate.
  now rewrite L.
Qed.
Lemma quote_safe s : Interior (encode s).
Proof.
  induction s as [|x xs IH];[apply NilField|].
  cbn [encode]. destruct (Nat.eqb x LF) eqn:NL.
  - apply eqb_true in NL. subst. cbn [quote Nat.eqb LF andb orb app paragraph].
    repeat (apply UnitField; [discriminate|discriminate|]). exact IH.
  - destruct (quote x _ _) eqn:Q.
    + exact (QuoteField x IH).
    + cbn [app]. destruct (Nat.eqb x 92) eqn:S.
      * apply eqb_true in S. subst. destruct xs as [|y ys];[discriminate|].
        change (orb (reserved y) (Nat.eqb y LF)=false) in Q.
        destruct (reserved y) eqn:R;[discriminate|].
        destruct (Nat.eqb y LF) eqn:Y;[discriminate|].
        rewrite ordinary_emit by assumption. rewrite ordinary_emit in IH by assumption.
        apply QuoteField. inversion IH;subst;auto. discriminate.
      * apply UnitField;[intro E;subst;discriminate|intro E;subst;discriminate|exact IH].
Qed.
Theorem arbitrary_repair_arity offset start before value after whole rich trailing :
  let fields:=map encode (before++value::after) in
  let raw:=rawFields offset start start (packFields fields) in
  let shape:=gridChoice (length fields) raw whole rich trailing in
  shape=layoutFields offset start fields /\ length shape=length fields.
Proof.
  intros fields raw shape. assert (A:enclosed fields).
  { unfold fields. induction (before++value::after);[exact I|]. split;[apply quote_safe|assumption]. }
  assert (C:shape=layoutFields offset start fields).
  { unfold shape,raw,fields in *. destruct before;apply required_edges;exact A. }
  split;[assumption|]. rewrite C. apply arity.
Qed.
Print Assumptions arbitrary_repair_arity.

(* A paragraph boundary in the payload has an in-field encoding.
   Escaped ampersands cannot start a boundary, even where the remainder
   happens to look exactly like the marker. *)
Fixpoint reopenField s:Text :=
  match s with
  | []=>[]
  | x::xs=>
    if Nat.eqb x 38 then
      match xs with
      | 35::120::50::48::50::57::59::t=>LF::reopenField t
      | _=>x::reopenField xs end
    else match xs with
      | []=>[x]
      | y::ys=>if unquote x true y then y::reopenField ys else x::reopenField xs
      end
  end.
Lemma reserved_false x : reserved x=false ->
  Nat.eqb x 92=false /\ Nat.eqb x 124=false /\ Nat.eqb x 38=false.
Proof.
  unfold reserved. destruct (Nat.eqb x 92),(Nat.eqb x 124),(Nat.eqb x 38);
  try discriminate;repeat split.
Qed.
Lemma plain_read x xs : reserved x=false ->
  reopenField (x::xs)=x::reopenField xs.
Proof.
  intros H. destruct (reserved_false x H) as [A [B C]].
  cbn [reopenField]. rewrite C. destruct xs;[reflexivity|]. unfold unquote. now rewrite A.
Qed.
Theorem literal_roundtrip s : reopenField (encode s)=s.
Proof.
  induction s as [|x xs IH];[reflexivity|].
  destruct (Nat.eqb x LF) eqn:L.
  - apply eqb_true in L. subst. change (LF::reopenField (encode xs)=LF::xs). now rewrite IH.
  - destruct (reserved x) eqn:R.
    + destruct (Nat.eqb x 92) eqn:S.
      * apply eqb_true in S. subst x.
        destruct xs as [|y ys];[reflexivity|].
        destruct (quote 92 true y) eqn:Q.
        -- change (reopenField ((if quote 92 true y then [92] else [])++
                     [92]++encode (y::ys)) = 92::y::ys). rewrite Q.
           change (92::reopenField (encode (y::ys))=92::y::ys). now rewrite IH.
        -- change (orb (reserved y) (Nat.eqb y LF)=false) in Q.
           destruct (reserved y) eqn:Y,(Nat.eqb y LF) eqn:N;try discriminate.
           change (reopenField ((if quote 92 true y then [92] else [])++
                     [92]++encode (y::ys)) = 92::y::ys).
           assert (P:quote 92 true y=false) by (change (orb (reserved y) (Nat.eqb y LF)=false);now rewrite Y,N).
           rewrite P,ordinary_emit by assumption.
           change ((if reserved y then y::reopenField (encode ys)
             else 92::reopenField (y::encode ys))=92::y::ys).
           rewrite Y. rewrite ordinary_emit in IH by assumption. now rewrite IH.
      * unfold reserved in R. rewrite S in R.
        destruct (Nat.eqb x 124) eqn:B.
        -- apply eqb_true in B. subst x. change (124::reopenField (encode xs)=124::xs). now rewrite IH.
        -- apply eqb_true in R. subst x. change (38::reopenField (encode xs)=38::xs). now rewrite IH.
    + rewrite ordinary_emit,plain_read by assumption. now rewrite IH.
Qed.
Print Assumptions literal_roundtrip.
