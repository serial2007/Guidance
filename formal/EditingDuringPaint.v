(* Compute the affected layout window from untrusted source calls.
   The caller supplies neither a difference nor a valid notification.
   A callback may inspect every intermediate document, even an invalid
   Markdown state, before choosing either endpoint and the next payload. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel StringEditor DirectUpdate Damage Reload RankSplice
               Selection Rank Balance RowIntervals SourceRows Deferred DeferredProgram.
Set Implicit Arguments.
Definition extend pending a :=
  match pending with None=>Some a | Some old=>Some (combine old a) end.
Definition accumulated initial current pending :=
  match pending with
  | None=>initial=current
  | Some a=>Notifications initial current a
  end.
Definition notify limit d sel v pending :=
  match bounds (source d) sel with
  | None=>pending
  | Some (pos,n)=>
    if writable limit (source d) pos n v
    then extend pending (notice (size (source (issue limit d sel v))) pos (size v))
    else pending
  end.
Lemma extend_at initial pending l old new r :
  accumulated initial (l++old++r) pending ->
  accumulated initial (l++new++r)
     (extend pending (notice (length (l++new++r)) (length l) (length new))).
Proof.
  destruct pending as [a|];cbn [extend accumulated];intro H.
  - exact (@More initial a l old new r H).
  - exact (@First initial l old new r H).
Qed.

Theorem issued_range initial limit d sel v pending :
  accumulated initial (units (source d)) pending ->
  accumulated initial (units (source (issue limit d sel v))) (notify limit d sel v pending).
Proof.
  intro H. unfold notify. rewrite issue_refines. unfold change.
  destruct (bounds (source d) sel) as [[a n]|] eqn:B;[|assumption].
  destruct (writable _ _ _ _ _) eqn:W;[|assumption].
  unfold writable in W. apply andb_iff in W. destruct W as [W _].
  apply capacity in W. destruct W as [_ [L _]].
  set (s:=units (source d)) in *.
  change (a<=length s) in L.
  pose proof (keep_length s a (proj1 (le_bool _ _) L)) as A.
  change (accumulated initial (units (spliceString (source d) a n v))
        (extend pending (notice (length (units (spliceString (source d) a n v))) a (length (units v))))).
  rewrite valid_splice. fold s. pose proof (decompose_at s a n) as P.
  rewrite P in H.
  pose proof (@extend_at initial pending (firstn a s) (selected s a n) (units v)
              (skipn (a+n) s) H) as J. now rewrite A in J.
Qed.

Inductive Burst :=
| Resume
| Input (sel:Selection) (payload:string) (next:Document->Burst).
Fixpoint applyDuring limit d pending seq :=
  match seq with
  | Resume => (d,pending)
  | Input sel v k =>
      let t:=issue limit d sel v in
      applyDuring limit t (notify limit d sel v pending) (k t)
  end.
Fixpoint specification limit d seq :=
  match seq with
  | Resume => d
  | Input sel v k =>
      let t:=change limit d sel v in
      specification limit t (k t)
  end.
Theorem every_prefix limit initial seq : forall d pending,
  accumulated initial (units (source d)) pending ->
  let '(t,window):=applyDuring limit d pending seq in
  t=specification limit d seq /\ accumulated initial (units (source t)) window.
Proof.
  induction seq as [|sel v k IH];intros d pending H;[now split|].
  cbn [applyDuring specification]. rewrite <-issue_refines.
  apply IH. now apply issued_range.
Qed.

(* A single final window includes both old and new physical rows,
   even when many edits shifted the suffix. Empty rows count as rows. *)
Definition row_update s t pending :=
  match pending with
  | None=>s=t
  | Some a=>
    let l:=firstn (front a) s in
    let r:=skipn (length s-back a) s in
    let changed x:=RowIntervals.affected (selected x (front a) (affected (length x) a)) l r in
    let left:=fst (startAt l) in
    let right:=tailRows (split r) in
    physical s=left++changed s++right /\ physical t=left++changed t++right
  end.
Theorem all_raw_arguments limit d seq :
  let '(t,window):=applyDuring limit d None seq in
  t=specification limit d seq /\
  row_update (units (source d)) (units (source t)) window.
Proof.
  pose proof (@every_prefix limit (units (source d)) seq d None eq_refl) as H.
  destruct (applyDuring _ _ _ _) as [t [a|]];cbn [accumulated row_update] in H|-*;
    destruct H as [E C];split;try assumption.
  destruct (restored_window C) as [_ [S T]].
  pose proof (f_equal physical S) as O. pose proof (f_equal physical T) as N.
  rewrite exactly_local in O,N. split;assumption.
Qed.
Print Assumptions issued_range.
Print Assumptions every_prefix.
Print Assumptions all_raw_arguments.

Require Import Functions FrameLifetime.
(* Bring the untrusted interactive source program into the same buffer
   semantics as the renderer. A stale/torn paint can intervene at every
   input, including before the first one and after the last one. *)
Fixpoint interleave limit c d (seq:Burst) (paints:list (list Attempt)) : list Work :=
  let '(prior,rest):=match paints with []=>([],[]) | e::es=>(e,es) end in
  map Pass prior ++
  match seq with
  | Resume => flat_map (map Pass) rest
  | Input sel v k =>
    let t:=issue limit d sel v in
    Action (Submit (input (Write sel v) c true true Damage.Empty) Return) ::
      interleave limit c t (k t) rest
  end.
Lemma skip_draws limit c d paints more :
  specAfter limit (c,d) (map Pass paints ++ more)=specAfter limit (c,d) more.
Proof. induction paints;[reflexivity|exact IHpaints]. Qed.
Lemma input_sequence limit c seq : forall d paints,
  specAfter limit (c,d) (interleave limit c d seq paints) =
  (c,specification limit d seq).
Proof.
  induction seq as [|sel v k IH];intros d [|e rest].
  - reflexivity.
  - cbn [interleave specification]. rewrite skip_draws.
    induction rest;[reflexivity|]. cbn [flat_map]. now rewrite skip_draws.
  - cbn [interleave specification app map specAfter meaning action environment fst snd send].
    rewrite <-issue_refines. apply IH.
  - cbn [interleave specification]. rewrite skip_draws.
    cbn [specAfter meaning action environment fst snd send].
    rewrite <-issue_refines. apply IH.
Qed.
Theorem direct_sequence limit broken c d seq paints p initialId finalId region :
  let start:=startAt broken c d p initialId in
  let work:=interleave limit c d seq paints in
  let state:=screenAfter broken limit p start work in
  let result:=renderStep p state (FrameLifetime.stable finalId region) in
  let '(t,window):=applyDuring limit d None seq in
  (ghostDirty state=true -> coversPixel region p=true) ->
  t=specification limit d seq /\
  row_update (units (source d)) (units (source t)) window /\
  pixel result=reference (F broken c t) p /\
  (reference (F broken c d) p<>reference (F broken c t) p -> ghostWritten result=true).
Proof.
  cbn zeta.
  pose proof (all_raw_arguments limit d seq) as W.
  destruct (applyDuring _ _ _ _) as [t window]. intros K. destruct W as [A B].
  split;[assumption|]. split;[assumption|].
  pose proof (@converges broken limit p (startAt broken c d p initialId)
                 (interleave limit c d seq paints) finalId region (start_ready _ _ _ _ _) K) as V.
  replace (reads (startAt broken c d p initialId)) with (c,d) in V by reflexivity.
  rewrite input_sequence,<-A in V. exact V.
Qed.
Print Assumptions direct_sequence.
