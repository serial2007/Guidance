(* A direct update is observed at publication time. No serialization,
   reopening or second full paint occurs on its implementation side. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Operations Rendering Schedule StringEditor Native NativeEdit Damage Transfer IndexedRows.
Require Import Notice Restriction KeptRuns InputMethod.
Set Implicit Arguments.

(* From arbitrary caller coordinates to native replacement instructions.
   The specification change uses spliceString directly. The implementation
   executes the extracted RangeBuilder methods, including both seam checks.
   The input grant is computed from the selection, not supplied by a test. *)
Definition issue limit d sel value :=
  match bounds (source d) sel with
  | None => d
  | Some (a,n) =>
      let src := units (source d) in
      if spliceable (length src) a n (size value) limit then
        match nativeRestrict limit (Some a) (Some (a+n)) (Some a) (Some n) (Some (size value)) with
        | None => d
        | Some (p,take,put,_) =>
          if Nat.eqb (size value) put then
            match nativeCommit src (nativeReplace src (Some (0,[])) (Some p) (Some take) (units value)) with
            | None => d
            | Some draft =>
              match writtenSelection src p take put draft with
              | Some result => replace d (asString result) (p+put)
              | None => d
              end
            end
          else d
        end
      else d
  end.
Theorem issue_refines limit d sel v : issue limit d sel v = change limit d sel v.
Proof.
  unfold issue, change, writable, endpoints, size.
  destruct (bounds _ _) as [[a n]|] eqn:B; [|reflexivity].
  destruct (spliceable _ _ _ _ _) eqn:C; [|reflexivity].
  rewrite (own_notice _ _ _ _ _ C),self_equal.
  unfold nativeReplace. pose proof (@bounds_authorized _ _ _ _ B) as P. unfold size in P. rewrite P.
  destruct (seam _ a) eqn:L, (seam _ (a+n)) eqn:R; try reflexivity.
  cbn [nativeCommit negb app skipn andb].
  replace (a-0) with a by (destruct a; reflexivity). rewrite <-app_assoc.
  pose proof (@exact_selection _ _ _ (units v) P L R) as X.
  unfold splice in X. rewrite X. reflexivity.
Qed.

(* The endpoint abstraction includes the whole spelling. A preparer may
   additionally carry a cursor, style and ownership map in its endpoint.
   Prove the stack transition before specializing to source versions. *)
Theorem transfer_ready {T:Type} (s t:T) past future :
  nativeTransfer false (t::past) future (fun x => Some (x,s)) =
  Some (t,past,s::future).
Proof. reflexivity. Qed.
Theorem transfer_roundtrip {T:Type} (s t:T) past future :
  match nativeTransfer false (t::past) future (fun x => Some (x,s)) with
  | Some (live,left,right) => nativeTransfer false right left (fun x => Some (x,live))
  | None => None
  end = Some (s,future,t::past).
Proof. reflexivity. Qed.
Theorem transfer_no_inverse {T U:Type} (src dst:list T) alias :
  nativeTransfer alias src dst (fun _ => @None (U*T))=None.
Proof. destruct src,alias;reflexivity. Qed.
Definition recall d (forward:bool) :=
  let past:=undoStack d in let future:=redoStack d in
  match nativeTransfer false (if forward then future else past)
          (if forward then past else future) (fun x=>Some (x,currentEnd d)) with
  | None => d
  | Some (s,remaining,inverse) =>
    document s (if forward then inverse else remaining)
      (if forward then remaining else inverse) (clip d) None
  end.
Definition preedit d draft :=
  document (currentEnd d) (undoStack d) (redoStack d) (clip d) draft.
Definition setSelection d sel :=
  match anchor sel,focus sel with
  | Offset a,Offset b =>
    if Nat.leb (upperEdge a b) (size (source d))
    then pointAt d (attention a b (attributes (attentionAt d))) else d
  | _,_ => d
  end.
Lemma select_refines limit d sel : setSelection d sel=send limit d (Select sel).
Proof.
  destruct sel as [[x|x] [y|y]];try reflexivity.
  cbn [setSelection send anchor focus]. unfold upperEdge.
  destruct (Nat.leb x y) eqn:L.
  - destruct (Nat.leb y _) eqn:Y.
    + now rewrite (leb_chain _ _ _ L Y).
    + now destruct (Nat.leb x (size (source d))).
  - apply swap_order in L. destruct (Nat.leb x (size (source d))) eqn:X.
    + now rewrite (leb_chain _ _ _ L X).
    + reflexivity.
Qed.
Definition insertClip limit d sel :=
  if Nat.eqb (size (clip d)) 0 then d else issue limit d sel (clip d).
Lemma clip_refines limit d sel : insertClip limit d sel = paste limit d sel.
Proof.
  unfold insertClip,paste. destruct (clip d);[reflexivity|apply issue_refines].
Qed.
Definition invoke limit d op :=
  match op with
  | Write sel payload => issue limit d sel payload
  | CommitText value => issue limit d (focused d) value
  | PasteHere => insertClip limit d (focused d)
  | Select sel => setSelection d sel
  | SetAttributes values =>
    let a:=attentionAt d in pointAt d (attention (origin a) (caret a) values)
  | PasteRange sel => insertClip limit d sel
  | CutRange sel =>
    match bounds (source d) sel with
    | Some (_,S _) =>
      let changed := issue limit d sel EmptyString in
      if accepted limit d sel EmptyString then
        let selection := pick limit d sel false in
        document (currentEnd changed) (undoStack changed) (redoStack changed) (clip selection) (composition changed)
      else d
    | _=>d
    end
  | CopyRange sel => pick limit d sel false
  | StepBack => recall d false
  | StepForward => recall d true
  | OpenSource s => document (snapshot s initialAttention) [] [] (clip d) None
  | ReplaceSource s =>
    document (snapshot s (attention 0 0 (attributes (attentionAt d))))
      (currentEnd d::undoStack d) [] (clip d) None
  | ComposeText value => preedit d (Some value)
  | InputMethodCommit delta count value draft=>invokeIME limit d delta count value draft
  | DropComposition | LeaveRow => preedit d None
  | Store | Redraw => d
  end.
Theorem implemented_request limit d e : invoke limit d e=send limit d e.
Proof.
  destruct e; try reflexivity; try apply select_refines; cbn [invoke send];
    try apply issue_refines; try apply clip_refines; try apply ime_refines.
  - rewrite issue_refines. unfold change, accepted, pick.
    destruct (bounds _ _) as [[a [|n]]|];try reflexivity.
    destruct (writable _ _ _ _ _); reflexivity.
  - unfold recall. destruct (undoStack d);reflexivity.
  - unfold recall. destruct (redoStack d);reflexivity.
Qed.
Print Assumptions transfer_roundtrip.

Definition temporaryText d :=
  match composition d with Some s => units s | None => [] end.
Definition paintBand temp att (d:Draw) pass :=
  ink (command d pass temp att) 0 (width d) (y0 d) (y1 d) true.
Definition layerStream temp att (d:option Draw) : list Ink :=
  match d with
  | None => []
  | Some drawable => map (paintBand temp att drawable) (passes drawable)
  end.
Definition expand d rows := flat_map (layerStream (temporaryText d) (attentionAt d)) rows.

(* The reference always starts from the source string. The live side
   instead receives the previously installed projection and its contents. *)
Definition freshKeys broken c d := frameKeys boundary broken c (inputUnits d).
Definition canonical broken c d := fresh paintRow c (freshKeys broken c d).
Definition F broken c d := expand d (visible (canonical broken c d)).
Record Machine := machine {
  logic : Document;
  lexicon : list Atom;
  installed : list (RowKey * option Draw)
}.
Definition tokensOf broken d := map (tokenize broken) (physical (inputUnits d)).
Definition invariant broken c m :=
  lexicon m=tokensOf broken (logic m) /\ installed m = canonical broken c (logic m).
Definition projection m := expand (logic m) (visible (installed m)).
Definition initial broken c d := machine d (tokensOf broken d) (canonical broken c d).
Theorem initialized broken c d : invariant broken c (initial broken c d).
Proof. split;reflexivity. Qed.
Definition advance broken c limit m e :=
  let d := invoke limit (logic m) e in
  let atoms := relex broken (physical (inputUnits d)) (lexicon m) in
  machine d atoms (update paintRow keyEq c (liveKeys c atoms) (installed m)).
Theorem step_law broken c limit m e :
  invariant broken c m ->
  logic (advance broken c limit m e) = send limit (logic m) e /\
  invariant broken c (advance broken c limit m e).
Proof.
  intros [L I]. split; [apply implemented_request|].
  unfold invariant, advance. cbn [lexicon installed logic].
  unfold tokensOf in *. rewrite L,relex_correct. split;[reflexivity|].
  unfold canonical, freshKeys in *. rewrite live_keys_exact,I. apply local_equals_fresh.
Qed.

Definition R broken c limit m e local width extra :=
  publish (projection (advance broken c limit m e)) local width extra.
Theorem direct_edit broken c limit m e p local width extra :
  invariant broken c m ->
  let next := advance broken c limit m e in
  let X := send limit (logic m) e in
  logic next=X /\ invariant broken c next /\
  applyOne (F broken c (logic m)) (R broken c limit m e local width extra) p
     (reference (F broken c (logic m)) p) =
     reference (F broken c X) p.
Proof.
  intro I. cbn zeta. destruct (step_law limit e I) as [A B].
  split; [exact A|]. split; [exact B|].
  unfold applyOne. rewrite direct_frame. unfold R. cbn [nextFrame].
  unfold projection. rewrite (proj2 B),A. reflexivity.
Qed.

Theorem published_edit broken c limit m e p local width stamp events :
  invariant broken c m ->
  let old := F broken c (logic m) in
  let updated := projection (advance broken c limit m e) in
  let expected := F broken c (send limit (logic m) e) in
  complete stamp (request local width old updated) events ->
  (reference old p <> reference expected p -> observed stamp p events=true) /\
  acceptPaint stamp p events updated (reference old p) = reference expected p.
Proof.
  intro I. cbn zeta. destruct (step_law limit e I) as [A B].
  unfold projection. rewrite (proj2 B),A.
  intro C. split.
  - exact (@different_pixels_are_written _ _ _ _ p _ _ C).
  - exact (@delivered_frame _ _ _ _ p _ _ C).
Qed.
Print Assumptions issue_refines.
Print Assumptions direct_edit.
Print Assumptions published_edit.

(* Changes of window conditions invalidate old layout keys independently
   of the text. No result from an earlier configuration may be used. *)
Definition configEq (a b:Config) : {a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Record Input := input {
  action:Request; environment:Config; narrow:bool; fixedWidth:bool; additional:Region
}.
Definition switch broken c c' m :=
  if configEq c c' then m else initial broken c' (logic m).
Definition process broken c limit m i :=
  advance broken (environment i) limit (switch broken c (environment i) m) (action i).
Theorem move_preserves broken c limit m i :
  invariant broken c m ->
  logic (process broken c limit m i)=send limit (logic m) (action i) /\
  invariant broken (environment i) (process broken c limit m i).
Proof.
  intro I. unfold process, switch. destruct (configEq c (environment i)) as [A|A].
  - subst. apply step_law. assumption.
  - apply (@step_law broken (environment i) limit (initial broken (environment i) (logic m))).
    apply initialized.
Qed.
Fixpoint expected limit c d events :=
  match events with
  | [] => (c,d)
  | i::rest => expected limit (environment i) (send limit d (action i)) rest
  end.
Fixpoint presentAll broken c limit m events p screen :=
  match events with
  | [] => screen
  | i::rest =>
    let next := process broken c limit m i in
    let event := publish (projection next) (narrow i) (fixedWidth i) (additional i) in
    presentAll broken (environment i) limit next rest p
      (applyOne (projection m) event p screen)
  end.
Theorem all_direct_updates broken limit events p :
  forall c m, invariant broken c m ->
  let result:=expected limit c (logic m) events in
  presentAll broken c limit m events p (reference (F broken c (logic m)) p)
    = reference (F broken (fst result) (snd result)) p.
Proof.
  induction events as [|i rest IH]; intros c m I; [reflexivity|].
  cbn zeta. cbn [presentAll expected].
  destruct (move_preserves limit i I) as [A B].
  assert (old : projection m = F broken c (logic m)) by (unfold projection; now rewrite (proj2 I)).
  assert (next : projection (process broken c limit m i) =
                 F broken (environment i) (logic (process broken c limit m i))).
  { unfold projection. now rewrite (proj2 B). }
  rewrite old. unfold applyOne. rewrite direct_frame. cbn [nextFrame]. rewrite next, (IH _ _ B), A.
  reflexivity.
Qed.
Theorem reread_corollary broken limit events p c d cuts :
  let final := expected limit c d events in
  let s := source (snd final) in
  let reopened := readString (storeString broken cuts s) in
  composition (snd final) = None ->
  reopened=s /\
  presentAll broken c limit (initial broken c d) events p (reference (F broken c d) p)
    = reference (F broken (fst final)
        (document (snapshot reopened (attentionAt (snd final))) [] [] EmptyString None)) p.
Proof.
  cbn zeta. intros settled.
  rewrite no_string_changes. split; [reflexivity|].
  etransitivity; [exact (@all_direct_updates broken limit events p c (initial broken c d) (initialized _ _ _))|].
  cbn [initial logic].
  unfold F,expand,temporaryText. rewrite settled. reflexivity.
Qed.
Print Assumptions all_direct_updates.
Print Assumptions reread_corollary.
