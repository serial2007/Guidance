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
Theorem copy_occurrence pre t rest base low high :
  (forall a, In a pre -> Nat.ltb (anchor a) (anchor t)=true) ->
  low<=anchor t -> anchor t<=high ->
  exists earlier, copy base low high (pre++t::rest)=
    earlier++shift base t::copy base low high rest.
Proof.
  intros Order L H. induction pre as [|a pre IH].
  - exists []. cbn [copy app]. apply le_bool in H.
    assert (C:Nat.ltb (anchor t) low=false).
    { destruct (Nat.ltb _ _) eqn:R;[|reflexivity]. unfold Nat.ltb in R.
      apply le_bool in R. exfalso. exact (no_cycle (trans R L)). }
    now rewrite C,H.
  - destruct (IH (fun b B=>Order b (or_intror B))) as [earlier E].
    cbn [app copy]. rewrite E. destruct (Nat.ltb (anchor a) low).
    + now exists earlier.
    + pose proof (Order a (or_introl eq_refl)) as A. unfold Nat.ltb in A.
      apply le_bool in A. assert (U:anchor a<=high) by
        (eapply trans;[apply le_S,le_n|exact (trans A H)]).
      apply le_bool in U. rewrite U. now exists (shift base a::earlier).
Qed.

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
Theorem formula_occurrence d m pre tail t (outer:Text) :
  mathObject d m (length pre) tail=Some t ->
  exists body suffix,
    tail=body++endToken d m++suffix /\ First d m tail (length body) /\
    complete (shift (length outer) t)
      ((outer++pre)++beginToken d m++tail) (outer++pre)
      (beginToken d m++body++endToken d m) suffix.
Proof.
  unfold mathObject. destruct (closeAt d m tail) as [k|] eqn:C;[|discriminate].
  intro E. injection E as E. subst t.
  destruct (exact_match d m tail C) as [b [r [T [L _]]]].
  exists b,r. split;[exact T|]. split;[rewrite L;now apply first_close|].
  rewrite T,<-L,(app_assoc b),(app_assoc (beginToken d m)).
  assert (W:length (beginToken d m)=mathWidth d m) by now destruct d,m.
  assert (Z:length (endToken d m)=mathWidth d m) by now destruct d,m.
  pose proof (@translate_and_replace outer pre (beginToken d m++b++endToken d m) r) as A.
  cbn zeta in A. rewrite !length_app,W,Z,!assoc in A. apply A. destruct d,m;discriminate.
Qed.

Theorem complete_formula d m body rest pos :
  Body d m body ->
  mathObject d m pos (body++endToken d m++rest)=
    Some (object pos (pos+length (beginToken d m++body++endToken d m))) /\
  mathObject d m pos body=None.
Proof.
  intro H. destruct (supply_end H) as [N B]. unfold mathObject. rewrite B,N,!length_app,!assoc.
  now destruct d,m.
Qed.

Theorem tag_or_label k pre rest stop (outer:Text) :
  close k (length pre) rest=Some stop ->
  exists body suffix,
    rest=(opener k::body++[closer k])++suffix /\
    complete (shift (length outer) (object (length pre) (S stop)))
      ((outer++pre)++rest) (outer++pre) (opener k::body++[closer k]) suffix.
Proof.
  intro H. apply paired in H as [b [r [f [-> [_ [_ ->]]]]]].
  exists b,r. assert (E:opener k::b++closer k::r=(opener k::b++[closer k])++r)
    by (cbn [app];now rewrite <-app_assoc).
  split;[exact E|]. rewrite E.
  pose proof (@translate_and_replace outer pre (opener k::b++[closer k]) r) as A.
  cbn zeta in A. cbn [length] in A. rewrite length_app in A. cbn [length] in A.
  rewrite !succ,zero in A. apply A. discriminate.
Qed.
Print Assumptions every_token.
Print Assumptions copy_occurrence.
Print Assumptions formula_occurrence.
Print Assumptions complete_formula.
Print Assumptions tag_or_label.
