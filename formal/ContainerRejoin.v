(* Block delivery at Reader's container boundary. The inputs are physical
   strings. ContainerProgram supplies prefix lengths, nesting and literal
   states, and ContainerRepairProgram decides whether a candidate commits.
   The content is the unmasked slice owned by each block before inline
   markup and glyph shaping. In particular E keeps its prefix. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Rendering Rank Balance NativeEdit FenceLookup
  FenceProgram FenceLexer Paste FenceWidth ScopeProgram ScopeNative Scopes
  ContainerProgram ContainerScope ContainerRepairProgram RowIntervals RetainedRows
  ContainerRepair.
Set Implicit Arguments.

Inductive Delivery :=
| LiteralError (raw:Text)
| Paragraph (levels:list nat) (slice:Text)
| Fenced (levels:list nat) (opener:Text) (literal:list Text).

(* MD_BLOCK_CODE creates the initial block even for zero payload events.
   The pending terminal LF does not manufacture another paragraph. *)
Definition host xs : list Text := match xs with []=>[[]] | _=>xs end.
Definition slice ctx s :=
  let obs:=scan ctx s in skipn (prefixLength s obs) s.
Lemma slice_body ctx s : slice ctx s=pendingText (ContainerProgram.body (scan ctx s)).
Proof.
  unfold slice. pose proof (source_partition ctx s) as [_ E].
  destruct (payload_suffix ctx s) as [left P]. unfold prefixLength.
  generalize (pendingText (ContainerProgram.body (scan ctx s))) P.
  intros x H. rewrite H, length_app, sub_tail. apply drop_prefix.
Qed.

Fixpoint payload ctx (rs:list Row) : list Text :=
  match rs with
  | (row s Code)::xs=>slice ctx s::payload (next (scan ctx s)) xs
  | _=>[]
  end.
Fixpoint deliver ctx (rs:list Row) : list Delivery :=
  match rs with
  | []=>[]
  | r::xs=>let s:=original r in
    let out:=next (scan ctx s) in
    match role r with
    | ErrorRow=>LiteralError s::deliver beginScope xs
    | Opening=>Fenced (parents out) (slice ctx s) (host (payload out xs))::deliver out xs
    | Code | Closing=>deliver out xs
    | Body=>Paragraph (parents out) (slice ctx s)::deliver out xs
    end
  end.
Definition joinRows unicode ctx xs := deliver ctx (decideRows unicode ctx xs).
Definition rejoin unicode s := joinRows unicode beginScope (physical s).

(* The prefix is removed by its measured length, with no search by text.
   A correctly bound group consumes both markers and only its payload.
   This handles arbitrary indentation, sibling lists and both fence kinds. *)
Lemma consume_group levels m pad middle ending rest :
  boundPair (context levels (Some m) pad) middle ending=true ->
  let ctx:=context levels (Some m) pad in
  let rs:=map (fun s=>row s Code) middle++row ending Closing::rest in
  payload ctx rs=map (slice ctx) middle /\
  deliver ctx rs=deliver (context levels None pad) rest.
Proof.
  rewrite candidate_exact. induction middle as [|s xs IH].
  - cbn [held andb]. destruct (complete _) eqn:C;[|discriminate]. intro G.
    cbn [map app payload deliver original role]. rewrite (held_inside levels m pad ending C).
    cbn [andb] in G. unfold continued in G. now rewrite G.
  - cbn [held]. destruct (complete (continued levels s)) eqn:C;[|discriminate].
    destruct (genuineCloser m (position (continued levels s))) eqn:G;[discriminate|]. intro H.
    specialize (IH H). cbn [map app payload deliver original role].
    rewrite (held_inside levels m pad s C). unfold continued in G. rewrite G. cbn [next].
    destruct IH as [P D]. now rewrite P,D.
Qed.
Theorem commit_bound_group unicode ctx opener middle ending levels m pad rest :
  kind (scan ctx opener)=Open ->
  next (scan ctx opener)=context levels (Some m) pad ->
  boundPair (context levels (Some m) pad) middle ending=true ->
  joinRows unicode ctx (opener::middle++ending::rest)=
    Fenced levels (slice ctx opener) (host (map (slice (context levels (Some m) pad)) middle))::
    joinRows unicode (context levels None pad) rest.
Proof.
  intros O N B. unfold joinRows.
  rewrite (@accepted_peers_restore unicode ctx opener middle ending levels m pad rest O N B).
  cbn [deliver original role]. rewrite N.
  destruct (@consume_group levels m pad middle ending
    (decideRows unicode (context levels None pad) rest) B) as [P D].
  now rewrite P,D.
Qed.
Print Assumptions commit_bound_group.

(* No premises about recognition. The marker width is derived from the
   payload, even when the payload itself contains markers or syntax faults. *)
Lemma nested_slice depth wave w :
  slice beginScope (header depth wave w)=delimiter wave w.
Proof. rewrite slice_body,opening_child. reflexivity. Qed.
Lemma payload_slice depth m xs :
  held (path depth) m (map (content depth) xs)=true ->
  map (slice (context (path depth) (Some m) 0)) (map (content depth) xs)=xs.
Proof.
  induction xs as [|x xs IH];[reflexivity|].
  cbn [map held]. rewrite continuing. cbn [complete position].
  destruct (genuineCloser _ _) eqn:G;[discriminate|]. intro H.
  rewrite IH by exact H. rewrite slice_body.
  pose proof (@held_inside (path depth) m 0 (content depth x)) as E.
  assert (C:complete (continued (path depth) (content depth x))=true)
    by now rewrite continuing.
  specialize (E C). fold (continued (path depth) (content depth x)) in E.
  rewrite continuing in E. cbn [position] in E. now rewrite E,G.
Qed.
Theorem nested_join unicode depth wave xs suffix :
  let w:=widthFor wave 0 (map rowText xs) in
  let op:=header depth wave w in
  let inside:=map (content depth) xs in
  let ending:=content depth (delimiter wave w) in
  joinRows unicode beginScope (op::inside)=
    LiteralError op::joinRows unicode beginScope inside /\
  joinRows unicode beginScope (op::inside++ending::suffix)=
    Fenced (path depth) (delimiter wave w) (host xs)::
      joinRows unicode (context (path depth) None 0) suffix.
Proof.
  intros w op inside ending. split.
  - unfold joinRows,op,inside,w. rewrite (proj1 (@every_nested_repair unicode depth wave xs suffix)).
    reflexivity.
  - pose proof (proj1 (@nested_peers depth wave xs)) as B.
    rewrite opening_child in B. cbn [next] in B.
    rewrite (@commit_bound_group unicode beginScope op inside ending (path depth)
      (mark wave w true) 0 suffix) by (try exact B;unfold op;now rewrite opening_child).
    unfold op,inside. rewrite nested_slice,payload_slice;[reflexivity|].
    apply compatible_data. apply arbitrary_code_paste.
Qed.

(* Arbitrary continued text in any container. Admission is expressed by
   the lexical predicates on the unconsumed physical suffix, not by an
   assumed role, level list or emitted block. A new list/quote child or
   a real opener has a different structure and is outside this rule. *)
Theorem continuation_slice unicode levels pad raw rest :
  let d:=continued levels raw in
  let q:=position d in
  complete d=true -> child q=None -> ContainerProgram.token q=None ->
  let ctx:=context levels None pad in
  joinRows unicode ctx (raw::rest)=
    Paragraph levels (pendingText q)::joinRows unicode ctx rest.
Proof.
  intros d q C I T ctx.
  assert (K:ContainerProgram.kept d=levels) by (apply complete_path;exact C).
  assert (O:scan ctx raw=view Prose q ctx).
  { unfold ctx,scan. cbn [parents active openingIndent]. fold (continued levels raw). fold d. rewrite C,K. fold q.
    unfold freshScope.
    assert (stop:forall n,descend n q=([],q))
      by (intros [|k];[reflexivity|cbn [descend];now rewrite I]).
    rewrite stop,T.
    assert (E:levels++[]=levels) by (clear;induction levels;cbn;congruence).
    now rewrite E. }
  unfold joinRows. cbn [decideRows]. rewrite O. cbn [kind next deliver original role].
  now rewrite slice_body,O.
Qed.
Print Assumptions continuation_slice.


(* A non-marker initial character leaves the continuation attached to
   the list within the quotes. No code or E owner leaks past the closing.
   The body after that character can contain any string. *)
Lemma plain_token text : readFence (120::text)=None.
Proof.
  unfold readFence,nativeRow.
  destruct text as [|a [|b [|c xs]]];try reflexivity;
    cbn [rowText];repeat match goal with
    |- context [Nat.eqb ?z 13] => destruct (Nat.eqb z 13) end;reflexivity.
Qed.
Lemma nested_paragraph unicode depth text suffix :
  let scope:=context (path depth) None 0 in
  joinRows unicode scope (content depth (120::text)::suffix)=
    Paragraph (path depth) (120::text)::joinRows unicode scope suffix.
Proof.
  intro scope.
  pose proof (@continuation_slice unicode (path depth) 0
      (content depth (120::text)) suffix) as P.
  rewrite continuing in P. cbn [position complete pendingText] in P.
  apply P;[reflexivity|reflexivity|].
  unfold ContainerProgram.token. cbn [pendingText]. now rewrite plain_token.
Qed.
Print Assumptions nested_join.
Print Assumptions nested_paragraph.

(* Proven on source insertion, not a supplied array of post-edit roles.
   The existing continuation, including all prefix characters, is outside
   the write. The subsequent block is delivered as a paragraph, even when
   the payload ended with blank lines. *)
Lemma insert_at pre post v past future :
  edit (history past (pre++post) future) (Replace (length pre) 0 v)=
  push (history past (pre++post) future) (pre++v++post).
Proof.
  unfold edit. cbn [now]. rewrite <-plus_n_O,length_app,le_plus.
  f_equal. exact (@write_exact pre [] post v).
Qed.
Theorem inserted_rejoins unicode depth wave text continuation cuts oldPast oldFuture :
  let data:=physical text in
  let w:=widthFor wave 0 (map rowText data) in
  let op:=header depth wave w in
  let middle:=map (content depth) data in
  let stop:=content depth (delimiter wave w) in
  let para:=120::headRow (split continuation) in
  let tail:=content depth para in
  let pre:=flatten (rows op middle) in
  let h:=history oldPast (pre++LF::tail) oldFuture in
  let edited:=edit h (Replace (length pre) 0 (LF::stop)) in
  let broken:=LiteralError op::joinRows unicode beginScope (middle++[tail]) in
  let fixed:=Fenced (path depth) (delimiter wave w) data::
               [Paragraph (path depth) para] in
  now edited=pre++(LF::stop)++(LF::tail) /\
  rejoin unicode (now h)=broken /\
  rejoin unicode (now edited)=fixed /\
  rejoin unicode (now (undo edited))=broken /\
  rejoin unicode (now (redo (undo edited)))=fixed /\
  rejoin unicode (readFile (pieces cuts (now edited)))=fixed.
Proof.
  intros data w op middle stop para tail pre h edited broken fixed.
  assert (F:physical pre=op::middle).
  { apply unflatten;[unfold op,header;rewrite clean_quote;apply clean_marker|apply clean_contents]. }
  assert (T:plain tail=true).
  { unfold tail,content. rewrite clean_quote. exact (suffix_plain continuation). }
  assert (D:plain stop=true).
  { unfold stop,content. rewrite clean_quote. apply clean_marker. }
  assert (P:rejoin unicode (pre++LF::tail)=broken).
  { unfold rejoin. rewrite last_break by exact T. rewrite F. cbn [app].
    unfold joinRows. cbn [decideRows]. unfold op. rewrite opening_child.
    cbn [kind next]. rewrite no_false_negative,held_prefix.
    - cbn [paired]. unfold tail,para. rewrite continuing.
      unfold genuineCloser,closesLine. cbn [pendingText position complete].
      rewrite <-physical_read,plain_token. reflexivity.
    - apply compatible_data. apply arbitrary_code_paste. }
  assert (Q:rejoin unicode (pre++(LF::stop)++(LF::tail))=fixed).
  { unfold rejoin.
    rewrite (app_assoc pre (LF::stop) (LF::tail)).
    rewrite last_break by exact T. rewrite last_break by exact D. rewrite F.
    rewrite <-app_assoc. cbn [app].
    pose proof (proj2 (@nested_join unicode depth wave data [tail])) as J.
    fold w op middle stop in J. rewrite J. unfold tail,para.
    rewrite nested_paragraph. reflexivity. }
  unfold edited,h. rewrite insert_at,read_pieces,undo_push,redo_push.
  cbn [now push]. tauto.
Qed.
Print Assumptions inserted_rejoins.

(* Prefix reuse is decided from the raw lines and the entire incoming
   stack, never merely from an unchanged string suffix. Only a run with
   no lookahead dependencies may be detached in this rule. *)
Fixpoint autonomous ctx (lines:list Text) : bool :=
  match lines with
  | []=>true
  | x::xs=>let o:=scan ctx x in
    match kind o with Prose=>autonomous (next o) xs | _=>false end
  end.
Lemma autonomous_prefix unicode ctx left rest :
  autonomous ctx left=true ->
  joinRows unicode ctx (left++rest)=
  joinRows unicode ctx left++joinRows unicode (outgoing ctx left) rest.
Proof.
  revert ctx. induction left as [|x xs IH];intro ctx;[reflexivity|].
  cbn [autonomous]. destruct (kind (scan ctx x)) eqn:K;try discriminate.
  intro H. unfold joinRows. cbn [app decideRows outgoing]. rewrite K.
  cbn [deliver original role app]. f_equal. exact (IH _ H).
Qed.
Theorem bounded_delivery unicode initial left opener middle ending right levels m pad :
  let ctx:=outgoing initial left in
  autonomous initial left=true ->
  kind (scan ctx opener)=Open ->
  next (scan ctx opener)=context levels (Some m) pad ->
  boundPair (context levels (Some m) pad) middle ending=true ->
  joinRows unicode initial (left++opener::middle++ending::right)=
    joinRows unicode initial left++
    Fenced levels (slice ctx opener) (host (map (slice (context levels (Some m) pad)) middle))::
    joinRows unicode (context levels None pad) right.
Proof.
  intros ctx A O N B. rewrite autonomous_prefix by exact A.
  f_equal. exact (@commit_bound_group unicode ctx opener middle ending levels m pad right O N B).
Qed.
Print Assumptions bounded_delivery.
