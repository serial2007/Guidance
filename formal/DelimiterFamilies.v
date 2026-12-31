(* Families with dynamic names or widths. The event inputs retain the
   source ranks. No ordering or uniqueness of the payloads is assumed. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rank Balance Rendering MathScope
  ScopeProgram ScopeNative Scopes SourceMarkup SourceLayers CellParagraphProgram.
Set Implicit Arguments.

(* The reverse index must return the first exact-width run, including
   the lookahead bit computed from the next run of that same width. *)
Inductive Nearest (w:nat) : list Tick -> Tick -> list Tick -> Prop :=
| Here t later : width t=w -> Nearest w (t::later) t later
| Farther t runs hit later :
    width t<>w -> Nearest w runs hit later -> Nearest w (t::runs) hit later.

Definition peer t runs :=
  match byWidth runs (width t) with
  | Some (u,_)=>Nat.eqb (para u) (para t)
  | None=>false end.

Theorem first_run w runs hit flag :
  byWidth runs w=Some (hit,flag) <->
  exists suffix, Nearest w runs hit suffix /\ flag=peer hit suffix.
Proof.
  split.
  - induction runs as [|t runs IH];[discriminate|].
    cbn [byWidth]. destruct (Nat.eqb w (width t)) eqn:E.
    + apply eqb_true in E. subst w. intro H. injection H as H P.
      subst hit flag. exists runs. split;[constructor|];reflexivity.
    + intro H. destruct (IH H) as [s [N F]]. exists s. split;[|exact F].
      constructor;[|exact N]. intro Q. rewrite Q,eq_refl_nat in E. discriminate.
  - intros [suffix [N ->]]. induction N.
    + cbn [byWidth]. subst w. now rewrite eq_refl_nat.
    + cbn [byWidth]. destruct (Nat.eqb w (width t)) eqn:E;[|assumption].
      apply eqb_true in E. congruence.
Qed.

Theorem tick_position id w runs z : z<>0 ->
  (endpoint id w runs=z <->
   exists hit suffix, Nearest w runs hit suffix /\ past hit=z /\
                      (para hit=id \/ peer hit suffix=false)).
Proof.
  intro Z. unfold endpoint,owns. split.
  - destruct (byWidth runs w) as [[hit flag]|] eqn:E;[|congruence].
    apply first_run in E as [suffix [N ->]]. destruct (Nat.eqb (para hit) id) eqn:A.
    + intro P. exists hit,suffix. apply eqb_true in A. auto.
    + destruct (peer hit suffix) eqn:B;[cbn;congruence|].
      intro P. exists hit,suffix. auto.
  - intros [hit [suffix [N [P H]]]].
    rewrite (proj2 (first_run w runs hit (peer hit suffix)) (ex_intro _ suffix (conj N eq_refl))).
    destruct H as [H|H];rewrite H;[rewrite eq_refl_nat|destruct (Nat.eqb _ _)];exact P.
Qed.

(* Maximal same-symbol discharge. A closer can consume several nested
   runs, but cannot jump over a different face, an intervening tag,
   or an opening wider than the remaining punctuation. *)
Inductive Discharge (c i:nat) : nat -> list Pending -> list (nat*nat) ->
                             list Pending -> list (nat*nat) -> Prop :=
| Done stack links : Discharge c i 0 stack links stack links
| PopMark n k a stack links rest out :
    k<=S n ->
    Discharge c i (S n-k) stack (connect a i links) rest out ->
    Discharge c i (S n) (pending (MarkdownMark c k) a::stack) links rest out.

Theorem exact_discharge c i stack : forall n links rest out,
  consumeMarks c n i stack links=Some (rest,out) <->
  Discharge c i n stack links rest out.
Proof.
  split.
  - revert n links. induction stack as [|p stack IH];intros [|n] links H;
      try (injection H as H L;subst;constructor);try discriminate.
    destruct p as [[ch k|name face attrs css|image target] a];try discriminate.
    cbn [consumeMarks styleAtOpen openedAt] in H.
    destruct (Nat.eqb ch c) eqn:C;[|discriminate].
    destruct (Nat.leb k (S n)) eqn:W;[|discriminate].
    apply eqb_true in C. subst ch. constructor;[now apply le_bool|].
    now apply IH.
  - intro H. induction H.
    + now destruct stack.
    + cbn [consumeMarks styleAtOpen openedAt].
      rewrite eq_refl_nat,(proj1 (le_bool _ _) H). exact IHDischarge.
Qed.

(* Balanced forests prescribe the nested matching independently of
   tagRun. Each emitted link carries its own two original row ranks,
   regardless of repetitions of the name or the nesting depth. *)
Inductive Forest :=
| Empty
| Element (name begin_ end_:nat) (children siblings:Forest).
Fixpoint events t : list Tag :=
  match t with
  | Empty=>[]
  | Element name a b xs rest=>
    OpenTag name a::events xs++EndTag name b::events rest end.
Fixpoint pairs barrier t : list (nat*nat) :=
  match t with
  | Empty=>[]
  | Element _ a b xs rest=>
    let inner:=pairs barrier xs in
    pairs barrier rest++(if andb (Nat.ltb barrier a) (Nat.ltb a b)
                         then (a,b)::inner else inner) end.

Theorem nested_tags barrier t : forall prior bad links,
  tagRun barrier (tags prior bad links) (events t)=
    tags prior bad (pairs barrier t++links).
Proof.
  induction t as [|name a b xs X rest R];intros prior bad links;[reflexivity|].
  cbn [events pairs tagRun tagStep]. rewrite tag_join,X.
  cbn [tagRun tagStep closesTag andb]. rewrite eq_refl_nat. cbn [andb].
  rewrite R,<-app_assoc. now destruct (andb (Nat.ltb barrier a) (Nat.ltb a b)).
Qed.
Print Assumptions first_run.
Print Assumptions tick_position.
Print Assumptions exact_discharge.
Print Assumptions nested_tags.
