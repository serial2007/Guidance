(* Full UTF-16 intervals. An occurrence is identified by its position in
   the input stream, never by equality of its payload or of a Qt glyph. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor Rank Balance NativeEdit Bridge
  SourceLex SourceMarkup MathKernel MathProgram MathScope MathRepair
  LocationProgram LocationLoop DelimiterLocation.
Set Implicit Arguments.

Definition extent t := S (last t)-first t.
Lemma past_positive n : n<>0 -> S (lastUnit n)=n.
Proof. destruct n;[congruence|]. unfold lastUnit. cbn [Nat.eqb Nat.sub].
  destruct n;reflexivity. Qed.

Lemma located base a z : a<z ->
  first (shift base (object a z))=base+a /\
  anchor (shift base (object a z))=base+a /\
  S (last (shift base (object a z)))=base+z.
Proof.
  intro H. split;[reflexivity|]. split;[reflexivity|].
  cbn [object shift last]. rewrite <-succ,past_positive;[reflexivity|].
  intro E. subst z. inversion H.
Qed.

Definition complete t (source front body tail:Text) :=
  first t=length front /\ S (last t)=length (front++body) /\
  selected source (first t) (extent t)=body /\
  forall payload, splice source (first t) (extent t) payload=front++payload++tail /\
    splice (splice source (first t) (extent t) payload)
           (first t) (length payload) body=source.

Theorem translate_and_replace (outer pre body post:Text) : body<>[] ->
  let a:=length pre in let z:=a+length body in
  complete (shift (length outer) (object a z))
           ((outer++pre)++body++post) (outer++pre) body post.
Proof.
  intros N a z.
  assert (P:a<z).
  { unfold z. destruct body;[congruence|].
    cbn [length]. rewrite succ. apply le_n_S,plus_left. }
  destruct (@located (length outer) a z P) as [A [_ Z]].
  unfold complete,extent. rewrite A,Z. unfold z,a.
  rewrite assoc,sub_plus,<-length_app.
  split;[reflexivity|]. split;[now rewrite !length_app|].
  split;[apply copy_exact|]. intro v. split;[apply write_exact|apply write_inverse].
Qed.

Fixpoint In {A} (x:A) xs := match xs with []=>False | a::tail=>a=x \/ In x tail end.

(* Selection by original anchor range commutes with relocation. The
   earlier anchors may belong to other paragraphs of the same source. *)

(* Width in the source, irrespective of which instruction occupies
   the slice. This includes malformed rows, objects, hidden syntax,
   toggles, escapes, entities, and line breaks. *)
Lemma join_slices xs ys : flat_map slice (xs++ys)=flat_map slice xs++flat_map slice ys.
Proof. induction xs;[reflexivity|]. cbn [app flat_map]. now rewrite IHxs,app_assoc. Qed.
Lemma all_positive fuel refs : forall prior s t,
  In t (lex fuel refs prior s) -> slice t<>[].
Proof.
  induction fuel;intros prior [|u s] t H;try solve [inversion H].
  all: cbn [lex In] in H;destruct H as [<-|H];try contradiction;try discriminate.
  - eapply IHfuel. exact H.
Qed.

Theorem every_token refs s earlier t later (outer:Text) :
  tokens refs s=earlier++t::later ->
  let pre:=flat_map slice earlier in let body:=slice t in let post:=flat_map slice later in
  let a:=length pre in
  complete (shift (length outer) (object a (a+length body)))
           (outer++s) (outer++pre) body post.
Proof.
  intro E. pose proof (lex_exact (length s) refs None s) as X.
  unfold tokens in E. rewrite E,join_slices in X. cbn [flat_map] in X.
  assert (N:slice t<>[]).
  { eapply (all_positive (length s) refs None s). rewrite E.
    clear. induction earlier;cbn;auto. }
  cbn zeta. rewrite <-X,(app_assoc outer). apply translate_and_replace,N.
Qed.

(* No premise gives the closing index. Recognition supplies the first
   legal, unescaped occurrence, plus the whole width of its terminator. *)
Definition mathObject d m pos tail :=
  match closeAt d m tail with
  | None=>None
  | Some k=>Some (object pos (pos+mathWidth d m+k+mathWidth d m))
  end.
