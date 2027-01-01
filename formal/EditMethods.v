(* Admission contracts for the SourceEdit::Edit interface. All lemmas
   here are checked before reintroducing a native member. The separate
   Clang import also checks that the native implementation refines the
   operations used here. Command authorization is distinct from whether
   or not a given authoring widget issued the intended command. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Native NativeEdit StringEditor IndexedRows
 Pieces Origins KeptRuns GrantProgram Grants Gap Proposal Outside Reload
 Publication Lifetime HistoryEntryProgram HistoryEntry PlanProgram PlannedInput
 Lineage Fields Endings SourceCall.
Set Implicit Arguments.

Record Draft := draft {
  base:NativeRoot; clock:Ticket; valid:bool; staged:bool;
  copied:nat; privateSpelling:Text
}.
Definition opened r t := draft r t true false 0 (Pieces.spelling r).
Theorem construct r t :
 let e:=opened r t in
 base e=r /\ clock e=t /\ valid e=true /\ staged e=false /\
 copied e=0 /\ privateSpelling e=Pieces.spelling r.
Proof. repeat split. Qed.

Theorem current live ok ready issued seen :
 nativeCurrent live ok ready issued seen=true <->
 live=true /\ ok=true /\ ready=true /\ issued=seen.
Proof.
 unfold nativeCurrent,publishable. destruct live,ok,ready;cbn;try intuition discriminate.
 split;[intro E;apply eqb_true in E;auto|intros [_ [_ [_ ->]]];apply self_equal].
Qed.
Theorem install limit t next :
 precedes t (bump limit t) /\
 (forall old, currentRoot (Publication.install old (revision old) true true next)=next).
Proof. split;[apply advances|intro old;rewrite complete_publish;reflexivity]. Qed.
Theorem load text rich :
 let r:=nativeLoad text rich in Pieces.content r=text /\ cache r=rich /\ soundRoot r /\ endingBasis r=[].
Proof. rewrite opened_root. repeat split. Qed.
Definition snapshot r := (Pieces.content r,cache r,Pieces.spelling r).
Theorem version r : soundRoot r ->
 snapshot r=(Pieces.content r,cache r,Pieces.content r).
Proof. intro E. unfold snapshot,soundRoot in *. now rewrite E. Qed.
Definition importVersion text := snapshot (nativeLoad text []).
Theorem imported text : importVersion text=(text,[],text).
Proof. reflexivity. Qed.
Theorem reload limit old text rich saved mixed allow deltas :
 soundRoot old -> libraryValid saved ->
 let next:=nativeReload limit old text rich saved mixed allow deltas in
 snapshot next=(text,rich,text) /\ endingBasis next=(if mixed then text else []).
Proof. intros O S. rewrite snapshot_reload by assumption. now split. Qed.

Definition wireVersion r raw :=
 if sameText (Pieces.content r) raw then Some (raw,cache r) else
 if sameText (normalized raw) (Pieces.content r) then Some (raw,cache r) else None.
Theorem serialized r raw :
 wireVersion r raw=Some (raw,cache r) <->
 raw=Pieces.content r \/ normalized raw=Pieces.content r.
Proof.
 unfold wireVersion. destruct (sameText _ _) as [E|E];[intuition|].
 destruct (sameText _ _);intuition congruence.
Qed.
Theorem restore ticket beforeSwap afterSwap old target :
 versionCommit ticket beforeSwap afterSwap old target=
  if unchanged ticket beforeSwap afterSwap then Some target else None.
Proof. apply version_exact. Qed.

Theorem applyText limit s a b payload receipt out :
 PlanProgram.prepare limit s a b payload=Some (receipt,out) ->
 let i:=PlanProgram.position receipt in let n:=PlanProgram.removed receipt in
 i+n<=length s /\ length out<=limit /\ out=firstn i s++payload++skipn (i+n) s.
Proof. apply prepare_inside. Qed.
(* Input positions are optional inclusive raw offsets. The native
   recovery bounds are half-open. A real offset zero is not a missing
   right neighbour, even though both lower-clamp to zero. *)
Require GapBinding.
Theorem recover_empty left right last rebase :
 GapBinding.recover left right None last true rebase=
    (GapBinding.startOf right,GapBinding.startOf right).
Proof. reflexivity. Qed.
Theorem recover_known left right first last missing :
 GapBinding.recover left right (Some first) (Some last) missing true=(first,S last).
Proof. now destruct missing,right. Qed.
Theorem retained_right left right first last :
 GapBinding.recover left (Some right) first last false false=
    (GapBinding.afterOf left,right).
Proof. now destruct first. Qed.
Theorem without_right left first last :
 GapBinding.recover left None first (Some last) false false=
    (GapBinding.afterOf left,S last).
Proof. now destruct first. Qed.

Theorem construct_ranges src basis target size runs gs :
 rawGrants src basis target size runs=Some gs ->
 basis=src /\ size=Some (length target) /\ ordered 0 gs /\
 (forall i a n, protected i runs -> within gs a n=true -> i<a \/ a+n<=i).
Proof. apply current_only. Qed.
Theorem begin_edit old new runs :
 corresponds (length old) (length new) 0 0 runs ->
 exists grants, rawGrants old old new (Some (length new)) runs=Some grants /\
   (forall a n, touchesGap 0 0 runs (length old) (length new) a n -> within grants a n=true).
Proof. apply grant_progress. Qed.
Definition prepareSpelling r empty anchored foreign :=
 if andb empty (andb anchored foreign) then Pieces.content r else Pieces.spelling r.
Theorem prepare_spelling r empty anchored foreign :
 soundRoot r -> prepareSpelling r empty anchored foreign=Pieces.content r.
Proof. unfold prepareSpelling,soundRoot. intros H. now rewrite H;destruct (andb _ _). Qed.

Theorem replace_one (l old v r:Text) :
 let s:=l++old++r in seam s (length l)=true -> seam s (length l+length old)=true ->
 proposeOne s (l++v++r) (length l) (length l+length old)=Some (l++v++r).
Proof. apply single_positive. Qed.
Theorem stage_proposal l old r candidate out :
 proposeOne (l++old++r) candidate (length l) (length l+length old)=Some out ->
 exists value, candidate=l++value++r /\ out=candidate /\
   NativeEdit.legal (l++old++r) 0 (Change l old value (Tail r)).
Proof. apply single_exact. Qed.
Theorem stage_ranges old proposed permitted deltas out :
 stageRanges old proposed permitted deltas 0 0 []=Some out ->
 out=proposed /\ exists p, before p=old /\ after p=proposed /\
   NativeEdit.legal old 0 p /\ scoped permitted 0 p.
Proof. apply one_authority. Qed.
Theorem stage capacity old proposed gs ds out tree receipts :
 rawStage capacity old proposed gs ds=Some (out,tree,receipts) ->
 out=proposed /\ tree=proposed.
Proof. apply stage_agreement. Qed.
Theorem publish_gaps t :
 NativeEdit.legal (before (full t)) 0 (full t) ->
 submitAll (before (full t)) 0 (full t) (Some (0,[]))=
   Some (execute (narrow [] t) (before (full t))).
Proof. apply native_gap_and_spelling. Qed.
Theorem assemble p :
 NativeEdit.legal (before p) 0 p ->
 submitAll (before p) 0 p (Some (0,[]))=Some (after p).
Proof. apply native_all_edits. Qed.
Theorem reconcile_owners pos earlier value rest p j limit :
 let old:=earlier++value::rest in let i:=length earlier in
 ascending pos (length old) -> pos i+1<=limit ->
 (retained p (pos i) j 1 -> inheritAt pos old p j limit=value) /\
 (inserted p j -> inheritAt pos old p j limit=absent).
Proof. cbn zeta. intros A H. split;[apply surviving_spelling;assumption|apply inserted_default]. Qed.
Theorem publish live ok ticket revision :
 nativePublish live ok ticket revision=true <->
 live=true /\ ok=true /\ ticket=revision.
Proof. apply native_gate. Qed.
Theorem commit t a b ok staged_ ready :
 checkBoth t a b ok staged_ ready=true <->
 t=a /\ t=b /\ ok=true /\ staged_=true /\ ready=true.
Proof. apply exact_tickets. Qed.
Print Assumptions construct_ranges.
Print Assumptions reconcile_owners.
Print Assumptions stage.
Print Assumptions commit.
