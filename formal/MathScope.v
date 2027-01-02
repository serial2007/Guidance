(* The UTF-16 program comes from MathScope::close, ::at and the call
   in maskMarkdown. Offsets in First are relative to the first unit
   following the opener. They count quoted units as well as visible ones. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender ScopeProgram MathKernel MathProgram.
Set Implicit Arguments.

Definition endToken (d m:bool) : Text :=
  if d then (if m then 36::36::[] else [36])
  else 92::(if m then 93 else 41)::[].
Definition beginToken (d m:bool) : Text :=
  if d then (if m then 36::36::[] else [36])
  else 92::(if m then 91 else 40)::[].

Lemma opener_is_recognized d m tail :
  let s:=beginToken d m++tail in
  (* Two adjacent dollars start display, not an empty inline span. *)
  (d=true -> m=false -> peek tail<>36) ->
  openMath (peek s) (peek (skipn 1 s))=true /\
  displayMath (peek s) (peek (skipn 1 s))=m /\
  mathWidth d m=length (beginToken d m) /\
  mathWidth d m=length (endToken d m).
Proof.
  destruct d,m;cbn zeta;intro H;try solve [repeat split].
  change (true=true /\ Nat.eqb (peek tail) 36=false /\ 1=1 /\ 1=1).
  destruct (Nat.eqb (peek tail) 36) eqn:E;[|repeat split].
  exfalso. apply (H eq_refl eq_refl). exact (eqb_true _ _ E).
Qed.

Lemma eq_refl_nat n : Nat.eqb n n=true.
Proof. induction n;auto. Qed.
Lemma token_here d m x xs :
  closesMath d m x (peek xs)=true <-> exists r, x::xs=endToken d m++r.
Proof.
  split.
  - destruct d,m; unfold closesMath; cbn [andb negb orb endToken].
    all: destruct (Nat.eqb x _) eqn:X;[apply eqb_true in X;subst x|discriminate].
    all: try solve [intro;exists xs;reflexivity].
    all: destruct xs as [|y ys];[discriminate|];cbn [peek andb];intro E;
         apply eqb_true in E;subst y;exists ys;reflexivity.
  - intros [r H]. destruct d,m;inversion H;reflexivity.
Qed.

(* The declarative grammar removes a single ordinary unit, a quoted
   pair, or the first complete terminator. No branch can skip an
   unescaped matching terminator. There is no rule crossing a forbidden
   line break or manufacturing the second unit of a partial closer. *)
Inductive First (d m:bool) : Text -> nat -> Prop :=
| EndHere r : First d m (endToken d m++r) 0
| Literal x y ys k :
    (forall r, x::y::ys<>endToken d m++r) ->
    stopsInline m x=false -> quotesNext x y=false ->
    First d m (y::ys) k -> First d m (x::y::ys) (S k)
| Quoted x y ys k :
    (forall r, x::y::ys<>endToken d m++r) ->
    stopsInline m x=false -> quotesNext x y=true ->
    First d m ys k -> First d m (x::y::ys) (S (S k)).

Lemma miss d m x xs :
  closesMath d m x (peek xs)=false <-> forall r, x::xs<>endToken d m++r.
Proof.
  split.
  - intros E r R. pose proof (proj2 (token_here d m x xs) (ex_intro _ r R)). congruence.
  - intro F. destruct (closesMath d m x (peek xs)) eqn:E;[|reflexivity].
    apply token_here in E. destruct E as [r R]. exfalso. now apply (F r).
Qed.

Lemma advance d m x y ys :
  closeAt d m (x::y::ys)=
    if closesMath d m x (peek (y::ys)) then Some 0 else
    if stopsInline m x then None else
    if quotesNext x y then bump 2 (closeAt d m ys)
    else bump 1 (closeAt d m (y::ys)).
Proof. reflexivity. Qed.

Theorem first_close d m s k :
  closeAt d m s=Some k <-> First d m s k.
Proof.
  split.
  - revert s k. fix IH 1. intros [|x xs] k;[discriminate|].
    destruct (closesMath d m x (peek xs)) eqn:E.
    + assert (Z: closeAt d m (x::xs)=Some 0) by (cbn [closeAt];now rewrite E).
      rewrite Z. intro J;injection J as J;subst k.
      apply token_here in E. destruct E as [r R]. rewrite R. constructor.
    + pose proof (IH xs) as short. destruct xs as [|y ys];[cbn [closeAt];rewrite E;now destruct (stopsInline m x)|].
      rewrite advance,E. destruct (stopsInline m x) eqn:B;[discriminate|].
      destruct (quotesNext x y) eqn:Q.
      * destruct (closeAt d m ys) as [p|] eqn:K;[|discriminate].
        cbn [bump Nat.add]. intro J;injection J as J;subst k.
        apply Quoted;[now apply miss|exact B|exact Q|exact (IH ys p K)].
      * destruct (closeAt d m (y::ys)) as [p|] eqn:K;[|discriminate].
        cbn [bump Nat.add]. intro J;injection J as J;subst k.
        apply Literal;[now apply miss|exact B|exact Q|exact (short p eq_refl)].
  - intro P. induction P as [r|x y ys p H B Q _ IH|x y ys p H B Q _ IH].
    + now destruct d,m.
    + rewrite advance,(proj2 (miss _ _ _ _) H),B,Q,IH. reflexivity.
    + rewrite advance,(proj2 (miss _ _ _ _) H),B,Q,IH. reflexivity.
Qed.

Lemma quoted_clean m x y :
  quotesNext x y=true -> stopsInline m y=false.
Proof.
  unfold quotesNext,stopsInline. destruct (Nat.eqb y 10),(Nat.eqb y 13),
     (Nat.eqb x 92),m;reflexivity || discriminate.
Qed.
Fixpoint allowed (m:bool) (s:Text) :=
  match s with []=>True | x::xs=>stopsInline m x=false /\ allowed m xs end.

(* A match identifies a unique source cut. There is a real, full
   delimiter in the view at that position; no invented closing glyph,
   skipped line break or modification of the suffix is possible. *)
Theorem exact_match d m s k :
  closeAt d m s=Some k ->
  exists payload rest, s=payload++endToken d m++rest /\
         length payload=k /\ allowed m payload.
Proof.
  intro P. apply first_close in P.
  induction P as [r|x y ys p H B Q _ IH|x y ys p H B Q _ IH].
  - exists [],r. repeat split.
  - destruct IH as [v [r [E [L A]]]]. exists (x::v),r.
    cbn [app length allowed]. now rewrite E,L.
  - destruct IH as [v [r [E [L A]]]]. exists (x::y::v),r.
    cbn [app length allowed]. rewrite E,L.
    repeat split;auto. exact (quoted_clean m x y Q).
Qed.

(* The scanner caches only failures, by delimiter family and mode. A
   later opener ends in '$', '(' or '['. Its final unit is not a slash,
   so it cannot quote the first unit of the suffix. This is essential:
   caching at arbitrary character boundaries would be unsound. *)
Lemma no_quoted_head x : x<>92 -> forall y, quotesNext x y=false.
Proof.
  intros H y. unfold quotesNext. destruct (Nat.eqb x 92) eqn:E;[|reflexivity].
  exfalso. apply H. now apply eqb_true.
Qed.

Definition finalOpener (d m:bool) := if d then 36 else if m then 91 else 40.

(* A descriptor at the current cursor is either the next owner or
   the current one. Previous spans end at or before the cursor. *)
Fixpoint InSpan (p:Span) (items:list Span) :=
  match items with []=>False | x::xs=>x=p \/ InSpan p xs end.

Definition passed i prefix :=
  forall p, InSpan p prefix -> Nat.leb (stop p) i = true.

(* Both code-fence families, a whitespace-only row or a cell transition
   are barriers. No test is made on glyphs inside a math fragment. *)

(* Editing any subrange of any later owner, even if the replacement
   introduces a matching closer of either family, cannot change this
   candidate when the separating owner persists. The reverse edit
   restores every UTF-16 unit, including all delimiter padding. *)

(* Independent column grammar. Within a field the only structural
   characters are a quoted pair or an unescaped bar. Markdown punctuation
   including incomplete math, styling, code and brackets is unrestricted. *)
Inductive Interior : Text -> Prop :=
| NilField : Interior []
| UnitField x xs : x<>92 -> x<>124 -> Interior xs -> Interior (x::xs)
| QuoteField y xs : Interior xs -> Interior (92::y::xs).
Fixpoint cellText (s:Text) : Text :=
  match s with
  | []=>[]
  | x::xs=>if orb (Nat.eqb x 92) (Nat.eqb x 124)
           then 92::x::cellText xs else x::cellText xs
  end.

Lemma lit_false u x : u<>x -> Nat.eqb u x=false.
Proof. intro H;destruct (Nat.eqb u x) eqn:B;[apply eqb_true in B;contradiction|reflexivity]. Qed.
Lemma field_end offset start i s suffix :
  Interior s ->
  rawFields offset start i (s++124::suffix)=
     span (offset+start) (offset+(length s+i)) false::
     rawFields offset (S (length s+i)) (S (length s+i)) suffix.
Proof.
  intro A. revert i. induction A as [|x xs B P _ IH|y ys _ IH];intro i;[reflexivity| |].
  - cbn [rawFields length app]. rewrite (lit_false B),(lit_false P),IH.
    now rewrite <-plus_n_Sm.
  - change (rawFields offset start (S (S i)) (ys++124::suffix)=
            span (offset+start) (offset+S (S (length ys+i))) false::
            rawFields offset (S (S (S (length ys+i)))) (S (S (S (length ys+i)))) suffix).
    rewrite IH. now rewrite <-!plus_n_Sm.
Qed.
Fixpoint packFields (rows:list Text) : Text :=
  match rows with
  | []=>[]
  | x::xs=>x++124::packFields xs
  end.
Fixpoint layoutFields offset start (rows:list Text) :=
  match rows with
  | []=>[]
  | x::xs=>let z:=length x+start in
           span (offset+start) (offset+z) false::layoutFields offset (S z) xs
  end.
Fixpoint enclosed (rows:list Text) :=
  match rows with []=>True | x::xs=>Interior x /\ enclosed xs end.
Lemma self_ltb n : Nat.ltb n n=false.
Proof. induction n;now cbn. Qed.
Lemma physical_fields offset start rows :
  enclosed rows ->
  rawFields offset start start (packFields rows)=layoutFields offset start rows.
Proof.
  revert start. induction rows as [|x xs IH];intros start H.
  - cbn [packFields rawFields]. now rewrite self_ltb.
  - destruct H as [V E]. cbn [packFields layoutFields].
    rewrite field_end by exact V. now rewrite IH.
Qed.
Lemma arity offset start rows :
  length (layoutFields offset start rows)=length rows.
Proof.
  revert start. induction rows as [|x xs IH];intro start;[reflexivity|].
  cbn [layoutFields length]. now rewrite IH.
Qed.
Lemma self_leb n : Nat.leb n n=true.
Proof. induction n;now cbn. Qed.
Theorem declared_columns offset start header tail alternative :
  let fields:=header::tail in
  enclosed fields ->
  fieldChoice (length fields) (rawFields offset start start (packFields fields)) alternative =
  layoutFields offset start fields.
Proof.
  intros fields E. unfold fieldChoice. rewrite physical_fields by exact E.
  rewrite arity,self_leb. reflexivity.
Qed.

(* Every field may carry arbitrary pasted text. It suffices to quote bar
   and slash in newly inserted literal content. The second parse can
   offer any competing interpretation, even one joining adjacent cells. *)

Corollary required_edges offset start header tail whole inline trailing :
  let fields:=header::tail in
  enclosed fields ->
  gridChoice (length fields) (rawFields offset start start (packFields fields)) whole inline trailing =
  layoutFields offset start fields.
Proof.
  intros fs E. unfold gridChoice. apply declared_columns. exact E.
Qed.

(* The shape guard is stronger than either candidate parser. If all
   complete field-sized pairs fit, the unconstrained inline interpretation
   has no influence. If retaining them would consume a required column,
   return the original oversized row for E instead of truncating it. *)

(* Success, just like failure, can be reused only if the cursor stays
   within the already scanned interval and at an escape-neutral seam. *)
