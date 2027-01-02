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

Definition advance broken c limit m e :=
  let d := invoke limit (logic m) e in
  let atoms := relex broken (physical (inputUnits d)) (lexicon m) in
  machine d atoms (update paintRow keyEq c (liveKeys c atoms) (installed m)).

Definition R broken c limit m e local width extra :=
  publish (projection (advance broken c limit m e)) local width extra.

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
