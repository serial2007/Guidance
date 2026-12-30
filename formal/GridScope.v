(* A delimiter and every body row must remain inside the precise sequence
   of container owners observed on the header. Equal depth is insufficient:
   closing an item and opening its sibling may recreate the same widths.
   Inputs are raw UTF-16 units. Whitespace trimmed on either side has its
   own extent; offsets are always relative to the untrimmed physical row. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering Rank Balance FenceProgram FenceLexer
               ContainerProgram ContainerScope ScopeProgram MathKernel MathProgram MathScope.
Set Implicit Arguments.

Lemma parent_count path : forall pos,
  Nat.eqb (length (kept (stay path pos))) (length path)=complete (stay path pos).
Proof.
  induction path as [|w tail IH];intros q;[reflexivity|].
  cbn [stay]. destruct (follow w q) as [p|];[|reflexivity].
  exact (IH p).
Qed.
Theorem same_owners ctx text :
  tableContinuation ctx text=true ->
  let result:=scan ctx text in
  complete (stay (parents ctx) (pos text 0 0))=true /\
  kind result=Prose /\ parents (next result)=parents ctx /\
  active (next result)=None.
Proof.
  unfold tableContinuation. rewrite parent_count.
  destruct (pipeIn text);[|discriminate].
  destruct (complete _) eqn:K;[|discriminate].
  destruct (markup _) eqn:M;[|discriminate].
  destruct (Nat.eqb _ _) eqn:N;[|discriminate].
  intros _. apply eqb_true in N.
  unfold scan in N,M|-*. rewrite K,(complete_path _ _ K) in N,M|-*.
  destruct (active ctx) as [m|].
  - unfold insideScope in M. cbn [markup kind] in M.
    unfold markup in M. cbn [kind] in M. match type of M with context[snd ?q]=>destruct (snd q) end;discriminate.
  - unfold freshScope in M,N|-*.
    destruct (descend _ _) as [levels p].
    destruct (ContainerProgram.token p);[discriminate|].
    cbn [next parents kind active] in N|-*.
    rewrite length_app in N.
    assert (E:levels=[]).
    { destruct levels as [|x xs];[reflexivity|].
      cbn [length] in N. rewrite <-plus_n_Sm in N.
      pose proof (le_n_S _ _ (plus_left (length (parents ctx)) (length xs))) as H.
      rewrite N in H. exfalso. clear -H.
      induction (length (parents ctx));[inversion H|]. apply IHn. now apply le_S_n. }
    assert (nilRight:forall l:Text,l++[]=l) by (induction l;cbn;congruence).
    rewrite E,nilRight. repeat split.
Qed.
Print Assumptions same_owners.
(* Continuations on either side of a blank or another list item
   cannot borrow a delimiter. Every observed continuation has the same
   entire stack, regardless of physically different indentation widths. *)
Theorem broken_owner ctx s :
  complete (stay (parents ctx) (pos s 0 0))=false \/
  parents (next (scan ctx s))<>parents ctx ->
  tableContinuation ctx s=false.
Proof.
  intro H. destruct (tableContinuation ctx s) eqn:T;[|reflexivity].
  destruct (same_owners ctx s T) as [K [_ [L _]]].
  destruct H;congruence.
Qed.

(* Qt's trim is a view of the input. Padding is arbitrary here, including
   tabs, surrogate pairs and whitespace from mixed list/quote prefixes. *)
Definition headWidth (trimmed:Text) :=
  match trimmed with 124::_=>0 | _=>prefixLength trimmed (scan beginScope trimmed) end.
Lemma table_skip trimmed :
  tablePayload trimmed=skipn (headWidth trimmed) trimmed.
Proof. destruct trimmed as [|c tail];[reflexivity|].
  do 125 (destruct c as [|c];[reflexivity|]). reflexivity.
Qed.
Lemma trim_partition trimmed :
  trimmed=firstn (headWidth trimmed) trimmed++tablePayload trimmed.
Proof. rewrite table_skip. symmetry. apply take_drop. Qed.
Definition columnOrigin pad s left :=
  length ((pad++firstn (headWidth s) s)++left).
Theorem absolute_column pad s left content right tail :
  tablePayload s=left++content++right ->
  selected (pad++s++tail) (columnOrigin pad s left) (length content)=content /\
  (forall replacement,
    splice (pad++s++tail) (columnOrigin pad s left) (length content) replacement=
    ((pad++firstn (headWidth s) s)++left)++replacement++right++tail).
Proof.
  intro E. pose proof (trim_partition s) as P. rewrite E in P.
  assert (S:pad++s++tail=((pad++firstn (headWidth s) s)++left)++content++right++tail).
  { remember (firstn (headWidth s) s) as prefix. rewrite P. now rewrite <-!app_assoc. }
  rewrite S. unfold columnOrigin.
  split;[apply copy_exact|]. intro v. apply write_exact.
Qed.
Theorem arbitrary_nested_cells pad trimmed left header tail whole rich trailing :
  let cols:=map cellText (header::tail) in
  let at_:=columnOrigin pad trimmed left in
  let raw:=rawFields at_ 1 1 (packFields cols) in
  gridChoice (length cols) raw whole rich trailing=layoutFields at_ 1 cols /\
  length (layoutFields at_ 1 cols)=S (length tail).
Proof.
  intros cols at_ raw. split.
  - unfold raw,cols. apply required_edges.
    assert (all:forall items, enclosed (map cellText items)).
    { induction items as [|s xs IH];[exact I|]. split;[apply cell_text_safe|assumption]. }
    exact (all (header::tail)).
  - rewrite arity. unfold cols. cbn [map length].
    f_equal. induction tail;cbn;congruence.
Qed.
Print Assumptions broken_owner.
Print Assumptions absolute_column.
Print Assumptions arbitrary_nested_cells.
