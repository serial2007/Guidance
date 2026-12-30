(* Two different coordinates. A definition has source and parser rows,
   but consumes no client row after the deferred E projection. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor ScopeProgram ScopeNative
  InlineProgram InlineScope InlineRepair RepairKernel RecoveryProgram Recovery
  RecoveryPaths Notice Restriction ReferenceProgram.
Set Implicit Arguments.

(* Non-document callbacks prevent a hidden run, even if the block emits
   no glyphs. This excludes empty code and the horizontal rule. *)
Fixpoint docs n := match n with 0=>[] | S k=>Document::docs k end.
Lemma no_content es :
  emptyOutput es=true <-> exists n, es=docs n.
Proof.
  induction es as [|x xs IH].
  - split;[intros;exists 0;reflexivity|reflexivity].
  - split.
    + destruct x;cbn;try discriminate.
      intro H. apply IH in H. destruct H as [n ->]. exists (S n). reflexivity.
    + intros [[|k] H];[discriminate|].
      cbn in H. injection H as A B. subst x. cbn. apply IH. now exists k.
Qed.

(* A materialized context has exactly the same ordered list of accepted
   runs as the source, including repeated names. The key denotes MD4C's
   normalized label observation. The reader can resolve multiple labels in
   one run, so lookup takes its entire ordered list of bindings. *)
Definition Binding := (nat * Text)%type.
Fixpoint firstKey (key:nat) (bindings:list Binding) :=
  match bindings with
  | []=>None
  | (id,value)::rest=>if Nat.eqb key id then Some value else firstKey key rest
  end.
Fixpoint full (names:Run->list Binding) runs :=
  match runs with
  | []=>[]
  | r::rs=>if accepted r then names r ++ full names rs else full names rs
  end.
Theorem context_exact (names:Run->list Binding) runs :
  bind runs=flat_map emitRun (catalog runs) /\
  full names runs=flat_map names (catalog runs).
Proof.
  induction runs as [|r rest [A B]];[now split|].
  cbn [bind full catalog]. destruct (accepted r);cbn [flat_map];now rewrite A,B.
Qed.
Lemma open_anywhere prefix suffix :
  containsOpen (prefix++91::suffix)=true.
Proof.
  induction prefix as [|x xs IH];[reflexivity|].
  cbn [app containsOpen]. rewrite IH. now destruct (Nat.eqb x 91).
Qed.
Theorem reparse_client names runs prefix suffix id :
  contextual runs (prefix++91::suffix)=
    flat_map emitRun (catalog runs)++prefix++91::suffix /\
  firstKey id (flat_map names (catalog runs))=firstKey id (full names runs).
Proof.
  unfold contextual. rewrite open_anywhere.
  destruct (context_exact names runs) as [A B]. now rewrite A,B.
Qed.
Theorem earlier_wins key a b rest :
  firstKey key ((key,a)::rest++[(key,b)])=Some a.
Proof.
  cbn [firstKey]. assert (E:Nat.eqb key key=true) by (induction key;auto).
  now rewrite E.
Qed.

(* skip() is indexed by physical source positions, including the LF at
   each step. For the final line without LF the last position is virtual,
   and is never part of the returned half-open source range. *)
Definition wireLines ls := flat_map (fun s:Text=>s++[LF]) ls.
Lemma raw_extent lines : forall start,
  skips start lines=start+length (wireLines lines).
Proof.
  induction lines as [|line tail IH];intro start.
  - cbn. apply plus_n_O.
  - cbn [skips wireLines flat_map]. rewrite IH. unfold nextRaw,wireLines.
    now rewrite !length_app,!assoc.
Qed.
Theorem hidden_extent ls heldLine :
  skips 0 ls=length (wireLines ls) /\
  visiblePart (keepHeld true true true true) heldLine=[heldLine] /\
  (forall a b c, visiblePart (keepHeld false a b c) heldLine=[]) /\
  (forall a b c, visiblePart (keepHeld a b c false) heldLine=[]).
Proof.
  rewrite raw_extent. repeat split. intros [] [] [];reflexivity.
Qed.
Theorem client_write left definitions client right replacement cuts :
  let prefix:=left++wireLines definitions in
  let start:=skips (length left) definitions in
  let old:=prefix++client++right in
  let updated:=splice old start (length client) replacement in
  selected old start (length client)=client /\
  updated=prefix++replacement++right /\
  splice updated start (length replacement) client=old /\
  readFile (pieces cuts updated)=prefix++replacement++right.
Proof.
  intros prefix start old updated.
  assert (E:start=length prefix) by (unfold start,prefix;now rewrite raw_extent,length_app).
  unfold updated,old. rewrite E,copy_exact,read_pieces,!write_exact. repeat split.
Qed.

(* Table fields are independent paragraphs of a single parse. Their bits
   belong to n+1+2*i, never to the rows preceding the synthetic suffix. *)
Lemma lookup_after {A} (before tail:list A) k :
  lookup (before++tail) (length before+k)=lookup tail k.
Proof. induction before;cbn;auto. Qed.
Lemma lookup_field {A} (g:A) prefix x rest :
  lookup (packFields g (prefix++x::rest)) (1+2*length prefix)=Some x.
Proof.
  induction prefix as [|y ys IH];[reflexivity|].
  cbn [app packFields length]. replace (1+2*S (length ys)) with (S (S (1+2*length ys))) by (cbn;now rewrite <-plus_n_Sm).
  change (lookup (packFields g (ys++x::rest)) (1+2*length ys)=Some x).
  exact IH.
Qed.
Theorem independent_cell {A} (parent previous:list A) gap value rest :
  lookup (parent++packFields gap (previous++value::rest))
         (fieldBit (length parent) (length previous))=Some value.
Proof.
  unfold fieldBit. rewrite <-assoc,lookup_after. apply lookup_field.
Qed.
Theorem parent_unmoved {A} (before after:list A) x sep fields :
  lookup ((before++x::after)++packFields sep fields) (length before)=Some x.
Proof. rewrite <-app_assoc. induction before;cbn;auto. Qed.

(* The repair text is arbitrary. The right endpoint is held by the same
   command on both sides. Releasing it can hide a row, without transferring
   any source authority to the dependent rows. *)
Theorem definition_cycle previous name target title f i rest data tail cuts :
  let label:=referenceLabel name in
  let edited:=flatten (rows label (target::title)) in
  let line:=lineUnit label (wholeLiteral label) 0 in
  let h:=history [] (data++label++tail) [] in
  let step:=edit h (EditRender.Replace (length data) (length label) edited) in
  sweep i 0 false [] (line::rest)=(line,true)::sweep (S i) 0 false [] rest /\
  revisit (stationary false) false false 1 2 1 true false 1=Wait /\
  prepareRun previous (hiddenFields f (label::target::title))=label::target::title /\
  oneVerdict false noLiteral=Install /\
  now step=data++edited++tail /\
  now (undo step)=now h /\ redo (undo step)=step /\
  readFile (pieces cuts (now step))=data++edited++tail.
Proof.
  intros label edited line h step.
  destruct (reference_exit previous name target title f i rest) as [A [_ [B [C _]]]].
  split;[exact A|]. split;[reflexivity|]. split;[exact B|]. split;[exact C|].
  unfold step,edit,h. cbn [now]. rewrite !length_app,assoc,le_plus,write_exact.
  rewrite undo_push,redo_push,read_pieces. repeat split.
Qed.
Print Assumptions no_content.
Print Assumptions reparse_client.
Print Assumptions client_write.
Print Assumptions independent_cell.
Print Assumptions parent_unmoved.
Print Assumptions definition_cycle.

(* Physical spelling survives isolation. Replacing the E glyphs by
   spaces in the declaration-only input keeps the next owner's address. *)
Theorem boundary_after_error left damagedRows right :
  let masked:=map maskRow damagedRows in
  let start:=length left in
  skips start masked=skips start damagedRows /\
  skipn (skips start masked) (left++wireLines damagedRows++right)=right.
Proof.
  intros masked start.
  assert (L:forall s, length (maskRow s)=length s).
  { unfold maskRow. induction s;cbn;congruence. }
  assert (E:length (wireLines masked)=length (wireLines damagedRows)).
  { unfold masked,wireLines. induction damagedRows;[reflexivity|].
    cbn [map flat_map]. now rewrite !length_app,L,IHdamagedRows. }
  rewrite !raw_extent,E. split;[reflexivity|].
  unfold start. now rewrite <-length_app,app_assoc,drop_prefix.
Qed.

(* Qt can include a following E row or image in an IME notification.
   The endpoint is computed from the restricted change. Even when the
   notification extends past the next separator it cannot cross it. *)
Theorem delivered_end limit p n k l r :
  Nat.leb (p+l+n+r) limit=true ->
  Nat.leb (p+l+k+r) limit=true ->
  let report:=nativeRestrict limit (Some (p+l)) (Some (p+l+n))
               (Some p) (Some (l+n+r)) (Some (l+k+r)) in
  receiptEnd report=Some (p+l+k) /\
  forall nextRow, p+l+k<nextRow ->
    match receiptEnd report with Some i=>i<nextRow | None=>False end.
Proof.
  intros A B report. unfold report.
  rewrite (native_selection limit p n k l r A B). now split.
Qed.

Theorem inline_payload :
  externalRun false true true=false /\
  externalRun false true false=true /\
  forall object image, externalRun true object image=true.
Proof. repeat split. Qed.
Print Assumptions boundary_after_error.
Print Assumptions delivered_end.
Print Assumptions inline_payload.

(* Every row the reverse replacement loop actually visits, including an
   image cell whose displayed text is just U+FFFC, must take its opening
   bracket from the source slice. This links the scheduled rank to the
   very same ordered reference context as an ordinary fresh parse. *)
Require Import RefHistory RefProjectionProgram RefProjection.
Theorem scheduled_context_single source pre c post names runs id :
  let schedule:=gather source 0 0 (pre++c::post) in
  member (length pre) (map index schedule) ->
  let field:=sourceField source c in
  contextual runs field=flat_map emitRun (catalog runs)++field /\
  firstKey id (flat_map names (catalog runs))=firstKey id (full names runs) /\
  decoded c=true /\ blocks c=1 /\ broken c=false.
Proof.
  intros schedule H field.
  pose proof (proj1 (at_rank source pre c post 0 0) H) as V.
  destruct (admitted source c V) as
    [_ [_ [_ [_ [_ [_ [_ [[l [r S]] [D [N [B _]]]]]]]]]]].
  unfold field. rewrite S. split.
  - exact (proj1 (reparse_client names runs l r id)).
  - split;[exact (proj2 (reparse_client names runs l r id))|now repeat split].
Qed.
Print Assumptions scheduled_context_single.
(* The rank used in the real call is a physical start and the read
   covers the entire interval, including internal line breaks. A broken
   leading line can coexist with a repaired later line in the same group. *)
Theorem scheduled_context source pre c post names runs id :
  let jobs:=schedule source 0 0 (pre++c::post) in
  member (rowsBefore pre) (map (fun j=>RefHistoryProgram.left (area j)) jobs) ->
  let field:=spelling source c in
  contextual runs field=flat_map emitRun (catalog runs)++field /\
  firstKey id (flat_map names (catalog runs))=firstKey id (full names runs) /\
  wasRead c=true /\ 0<parsedWidth c /\
  (priorWidth c=1 -> errorRow (newHead c)=false) /\
  length (drawn source c)=parsedWidth c.
Proof.
  intros jobs H field.
  pose proof (proj1 (starts_at source pre c post 0 0) H) as V.
  destruct (group_admitted source c V) as
    [_ [_ [_ [_ [_ [_ [_ [_ [[l [r S]] [D B]]]]]]]]]].
  unfold field. rewrite S. split.
  - exact (proj1 (reparse_client names runs l r id)).
  - split;[exact (proj2 (reparse_client names runs l r id))|].
    split;[exact D|]. split;[apply le_n_S,le_0_n|]. split;[exact B|].
    unfold drawn. rewrite V. apply changed_height.
Qed.
Print Assumptions scheduled_context.
