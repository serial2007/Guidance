(* The destination precedes all MIME reads. Spans and markup are not
   supplied by a cooperative caller. Keep selection direction in the
   admission decision, even when the endpoints describe equal text. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Operations Rendering StringEditor NativeEdit
  Schedule Damage DirectUpdate Functions BlockSlice Paths Clipboard
  Endings PasteProgram.
Set Implicit Arguments.

Record Destination := destination {
  owner:nat; shown:bool; writable:bool; state:Document
}.
Definition atDestination captured live :=
  owner captured=owner live /\ shown captured=shown live /\
  writable live=true /\ origin (attentionAt (state captured))=origin (attentionAt (state live)) /\
  caret (attentionAt (state captured))=caret (attentionAt (state live)).
Definition matches (x y:bool) := if x then y else negb y.
Lemma matches_iff x y : matches x y=true <-> x=y.
Proof. destruct x,y;split;try reflexivity;discriminate. Qed.

(* A notification can invalidate the command while the clipboard is
   being obtained, converted or delivered. A later undo to the same
   text or a second event with zero lengths cannot revive it. *)
Definition Notice := (nat*nat)%type.
Fixpoint liveSince (events:list Notice) :=
  match events with
  | []=>true
  | (removed,added)::rest=>
    andb (andb (Nat.eqb removed 0) (Nat.eqb added 0)) (liveSince rest)
  end.
Definition current captured events live :=
  let a:=attentionAt (state captured) in let b:=attentionAt (state live) in
  clipboardTarget (Nat.eqb (owner captured) (owner live)) (liveSince events)
    (writable live) (matches (shown captured) (shown live))
    (Nat.eqb (origin a) (origin b)) (Nat.eqb (caret a) (caret b)).
Theorem target_iff captured events live :
  current captured events live=true <-> liveSince events=true /\ atDestination captured live.
Proof.
  unfold current,clipboardTarget,atDestination.
  split.
  - intro H. apply andb_iff in H as [H P]. apply andb_iff in H as [H A].
    apply andb_iff in H as [H S]. apply andb_iff in H as [H W].
    apply andb_iff in H as [O V]. apply eqb_true in O,A,P. apply (proj1 (matches_iff _ _)) in S. repeat split;auto.
  - intros [V [O [S [W [A P]]]]]. apply (proj2 (matches_iff _ _)) in S. now rewrite O,V,W,A,P,S,!self_equal.
Qed.
Theorem expired captured before after removed added live :
  (removed<>0 \/ added<>0) ->
  current captured (before++(removed,added)::after) live=false.
Proof.
  intros H. assert (K:liveSince (before++(removed,added)::after)=false).
  { induction before as [|[a b] rest IH].
    - destruct removed,added;try reflexivity. destruct H;contradiction.
    - cbn [app liveSince]. rewrite IH. now destruct (Nat.eqb a 0),(Nat.eqb b 0). }
  unfold current,clipboardTarget. rewrite K. now destruct (Nat.eqb _ _).
Qed.
Print Assumptions target_iff.
Print Assumptions expired.

(* The browser or importer supplies a converted string independently of
   the text and Markdown alternatives. Empty alternatives never erase
   a selection. A literal destination never runs the object converter. *)
Record Offer := offer {
  text:string; markdown:string; rich:bool; conversion:string
}.
Definition nonempty x := match x with EmptyString=>false | _=>true end.
Definition content x := hasContent (size x).
Lemma length_test s : content s=nonempty s.
Proof. now destruct s. Qed.
Definition payload prefer literal data :=
  let p:=content (text data) in let m:=content (markdown data) in
  let converted:=if importContent prefer literal p m (rich data)
                 then conversion data else EmptyString in
  if content converted then converted else
  if preferSource prefer literal p m then markdown data else text data.
Definition specification (prefer literal:bool) data :=
  let fallback:=if nonempty (text data) then text data else markdown data in
  if literal then fallback else
  if andb (nonempty (text data)) (negb prefer) then text data else
  if andb (nonempty (markdown data)) (negb (rich data)) then markdown data else
  if nonempty (conversion data) then conversion data else
  if nonempty (markdown data) then markdown data else text data.
Theorem selection_exact prefer literal data :
  payload prefer literal data=specification prefer literal data.
Proof.
  destruct data as [p m r c]. unfold payload,specification.
  repeat rewrite length_test. destruct p,m,c,r,prefer,literal;reflexivity.
Qed.
Theorem literal_destination prefer plain md rich converted :
  payload prefer true (offer plain md rich converted)=
    match plain with EmptyString=>md | _=>plain end.
Proof. rewrite selection_exact. now destruct plain. Qed.

(* The issue command is built only after resolving the host and rechecking
   the target. RawCode normalizes external CR and CRLF to a single LF. *)
Definition logicalText x := asString (normalized (units x)).
Definition dispatch captured live changes completed prefer literal data :=
  let v:=payload prefer literal data in
  if andb (andb completed (current captured changes live)) (content v)
  then CommitText (logicalText v) else Redraw.
Definition run limit captured live changes completed prefer literal data :=
  invoke limit (state live) (dispatch captured live changes completed prefer literal data).
Theorem declined limit captured live changes completed prefer literal data :
  (completed=false \/ current captured changes live=false \/
    specification prefer literal data=EmptyString) ->
  run limit captured live changes completed prefer literal data=state live.
Proof.
  unfold run,dispatch. rewrite selection_exact,length_test.
  intros [K|[K|K]];rewrite K;try reflexivity.
  - now destruct completed.
  - now destruct completed,(current _ _ _).
Qed.
Theorem admitted limit captured live changes prefer literal data :
  atDestination captured live -> liveSince changes=true ->
  specification prefer literal data<>EmptyString ->
  run limit captured live changes true prefer literal data=
    change limit (state live) (focused (state captured))
      (logicalText (specification prefer literal data)).
Proof.
  intros D H P. unfold run,dispatch.
  rewrite (proj2 (target_iff _ _ _) (conj H D)),selection_exact,length_test.
  destruct D as [_ [_ [_ [A B]]]]. unfold focused. rewrite A,B.
  destruct (specification _ _ _);[contradiction|apply issue_refines].
Qed.
Print Assumptions admitted.
Print Assumptions declined.

(* Full copy-to-receipt path for a source-only selection. No constraint
   on the spelling of either document, only the LF clipboard contract,
   legal selection seams and the target's representable capacity. *)
Definition fromMime (m:Mime) :=
  offer (asString (plain m))
        (match md m with None=>EmptyString | Some s=>asString s end)
        (match internal m with None=>false | Some _=>true end) EmptyString.
Theorem captured_rows rows left v right richMode foreign prefer literal :
  spellRows rows=left++units v++right ->
  let raw:=sliceRows (length left) (length left+size v) 0 rows in
  let data:=fromMime (nativeClipboard true true richMode raw foreign) in
  specification prefer literal data=v.
Proof.
  intro H. cbn zeta. unfold size. rewrite (any_clip _ _ _ _ H).
  destruct richMode;unfold fromMime;unfold nativeClipboard,copySource;cbn [andb plain md internal];
    rewrite exact_string;destruct prefer,literal,v;reflexivity.
Qed.

Theorem paste_frame limit broken c m p i extra local width c' v l x r rev
    captured target changes prefer literal data :
  state target=logic m -> atDestination captured target -> liveSince changes=true ->
  specification prefer literal data=v -> v<>EmptyString ->
  invariant broken c m ->
  units (source (logic m))=l++x++r ->
  focused (state captured)=choose rev (length l) (length l+length x) ->
  endpoints (source (logic m)) (length l) (length x)=true ->
  Nat.leb (length l+length x+length r) limit=true ->
  Nat.leb (length l+length r+size (logicalText v)) limit=true ->
  let op:=dispatch captured target changes true prefer literal data in
  let before:=reference (F broken c (logic m)) p in
  let next:=runCall broken limit p (buffer c m i before false false)
              (Submit (input op c' local width extra) Return) in
  let result:=exactCommit (logic m) l r (logicalText v) in
  let after:=reference (F broken c' result) p in
  logic (live next)=result /\
  currentEnd (invoke limit (logic (live next)) StepBack)=currentEnd (logic m) /\
  invoke limit (invoke limit (logic (live next)) StepBack) StepForward=result /\
  (before<>after -> ghostDirty next=true) /\
  (forall area, (ghostDirty next=true -> coversPixel area p=true) ->
      pixel (finish p next area)=after).
Proof.
  intros T D H K N I A B C X Y.
  assert (Z:dispatch captured target changes true prefer literal data=CommitText (logicalText v)).
  { unfold dispatch. rewrite selection_exact,K,length_test,(proj2 (target_iff _ _ _) (conj H D)).
    destruct v;[contradiction|reflexivity]. }
  rewrite Z. destruct D as [_ [_ [_ [F G]]]].
  unfold focused in B. rewrite F,G,T in B.
  exact (@commit_observable limit broken c m p i extra local width c' (logicalText v) l x r rev I A B C X Y).
Qed.
Print Assumptions captured_rows.
Print Assumptions paste_frame.

(* Clipboard ownership can change focus while a cut publishes its copy.
   The already delivered copy belongs to the OS. Only a still-live
   destination may consume the removal grant. *)
Definition removeAfterCopy limit captured target events :=
  if current captured events target then
    invoke limit (state target) (CutRange (focused (state target)))
  else state target.
Theorem current_cut limit captured target events :
  liveSince events=true -> atDestination captured target ->
  removeAfterCopy limit captured target events=
    send limit (state target) (CutRange (focused (state captured))).
Proof.
  intros V D. unfold removeAfterCopy. rewrite (proj2 (target_iff _ _ _) (conj V D)).
  destruct D as [_ [_ [_ [A B]]]]. unfold focused. now rewrite A,B,implemented_request.
Qed.
Theorem stale_cut limit captured target events :
  (liveSince events=false \/ ~atDestination captured target) ->
  removeAfterCopy limit captured target events=state target.
Proof.
  intro N. unfold removeAfterCopy. destruct (current _ _ _) eqn:E;[|reflexivity].
  apply target_iff in E. destruct E as [V D]. destruct N;[congruence|contradiction].
Qed.
Print Assumptions current_cut.
Print Assumptions stale_cut.

(* At the external HTML/text decision, TSV and Markdown-looking plain
   alternatives cannot steal a parsed grid, even if all cells are empty. *)
Theorem parsed_grid md rich defaultMD plainEmpty emptyView other image formula looks carrier code :
 md=true \/ rich=true ->
 webChoice md rich defaultMD plainEmpty false emptyView true other image formula looks carrier code=WebFragment.
Proof.
 intros H. unfold webChoice,externalMarkup.
 destruct emptyView,defaultMD,plainEmpty,md,rich;cbn;intuition discriminate.
Qed.
Theorem literal_grid plainEmpty emptyView other image formula looks carrier code :
 webChoice false false false plainEmpty false emptyView true other image formula looks carrier code=WebContinue.
Proof. now destruct emptyView. Qed.
Print Assumptions parsed_grid.
Print Assumptions literal_grid.
