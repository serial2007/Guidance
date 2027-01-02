(* One actual InputMethodEvent, including a synchronous event emitted
   while leaving a widget. Further deliveries stay separate operations
   in the same session. Preview text never supplies the committed bytes. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Rendering StringEditor NativeEdit Balance
  TypingProgram InputStream IMEProgram InputMethod DirectUpdate IMEFrame CompositionLifetime.
Require IntentTape SemanticProgram SourceRows QtComposition PreeditObject PreeditPosition.
Inductive Dispatch:=Normal | FromCommit | FromReset | Clear.
Record Boundary:=boundary {
 nested:bool; pendingInitially:bool; focusedHere:bool;
 afterCommit:bool; stillFocusedHere:bool; afterReset:bool
}.
Definition permitted b route :=
 let '(send,reset,cancel):=settlement (nested b) (pendingInitially b) (focusedHere b)
             (afterCommit b) (stillFocusedHere b) (afterReset b) in
 match route with Normal=>true|FromCommit=>send|FromReset=>reset|Clear=>cancel end.
Record Event:=event {
 channel:Dispatch; context:Boundary; provisional:nat; reports:list Notice;
 initial:Attention; latest:Attention;
 relative:Argument; removed:Argument; payload:string; draft:string;
 inputMode:InputStream.Context; nextModes:list InputStream.Context;
 undoBefore:list Endpoint; redoBefore:list Endpoint; clipboard:string; appearance:option Text
}.
Definition contextOf (state:InputStream.Context*list InputStream.Context) (_:Text):=fst state.
Definition nextContext (state:InputStream.Context*list InputStream.Context) (_:Text) :=
 match snd state with []=>state|m::t=>(m,t) end.
Definition currentPayload x :=
 let data:=units (payload x) in
 let runs:=dispatch contextOf nextContext (length data) (inputMode x,nextModes x) data in
 asString (flat_map (fun v=>v) runs).
Lemma delivered_units x:currentPayload x=payload x.
Proof.
 unfold currentPayload.
 rewrite (proj1 (exactly_once contextOf nextContext (units (payload x)) (inputMode x,nextModes x) (le_n _))).
 apply exact_string.
Qed.
Definition asEvent x :=
 match channel x with
 | Clear=>InputMethodCommit (Offset 0) (Offset 0) EmptyString EmptyString
 | _=>InputMethodCommit (relative x) (removed x) (payload x) (draft x)
 end.
Definition deliveredEvent x :=
 match channel x with
 | Clear=>InputMethodCommit (Offset 0) (Offset 0) EmptyString EmptyString
 | _=>InputMethodCommit (relative x) (removed x) (currentPayload x) (draft x) end.
Lemma deliveries x:deliveredEvent x=asEvent x.
Proof. unfold deliveredEvent;rewrite delivered_units;reflexivity. Qed.
Definition unit u:=match u with IntentTape.Start _=>LF |IntentTape.Glyph _ c _=>c end.
Definition oldText s:=asString (map unit (skipn 1 (IntentTape.tape s))).
Definition stateAt s (x:Event) a:=document (snapshot (oldText s) a) (undoBefore x) (redoBefore x) (clipboard x) None.
Definition liveReports es :{unchanged es}+{~unchanged es}.
Proof.
 destruct (held es) eqn:H.
 - left;now apply lifetime.
 - right;intro C;apply lifetime in C;congruence.
Defined.
Definition heldOverlay x:=previews (provisional x) (overlay (initial x) None).
Definition owner x :=
 if active (heldOverlay x) then
   if liveReports (reports x) then initial x else latest x
 else latest x.
Definition released x :=
 if active (heldOverlay x) then
   if held (reports x) then selection (update (heldOverlay x) true false) else latest x
 else latest x.
Lemma current_owner x:released x=owner x.
Proof.
 unfold released,owner. destruct (active (heldOverlay x));[|reflexivity].
 unfold heldOverlay. rewrite any_projection. cbn [selection pending drawn].
 destruct (liveReports _) as [L|N].
 - apply lifetime in L;now rewrite L.
 - destruct (held _) eqn:E;[exfalso;apply N;now apply lifetime|reflexivity].
Qed.
Definition clipAt s x p value :=
 let start:=IMEProgram.start p in let target:=IMEProgram.target p in
 let old:=IntentTape.tape s in
 match IntentTape.applyRange old (S start) (deleted p) [] with
 | None=>None
 | Some rest=>match skipn target rest with
   | []=>None
   | first::_=>
     let role:=match first with IntentTape.Start r |IntentTape.Glyph r _ _=>r end in
     let make:=fun c=>IntentTape.Glyph (IntentTape.stable role) c (appearance x) in
     option_map (fun body=>IntentTape.sheet body (IntentTape.frames s))
       (IntentTape.applyRange rest (S target) (erased p) (map make value))
   end end.

(* A split operation removes its directed selection first. Position
   and length of the second cut refer to the remaining text. *)
Definition effects limit s x a (process:Document->IMEProgram.Plan->string->string->Text) :=
 let d:=stateAt s x a in
 match asEvent x with
 | InputMethodCommit delta count text pre=>
 if permitted (context x) (channel x) then
 if Nat.leb (size (source d)) limit then
 match resolve limit (size (source d)) (focused d) delta count (size text) (size pre) with
 | None=>Some s
 | Some p=>if safeCuts (source d) (IMEProgram.start p) (deleted p) (IMEProgram.target p) (erased p)
     then match text,erased p with
       | EmptyString,0=>Some s
       | _,_=>clipAt s x p (process d p text pre)
       end
     else Some s end
 else Some s else None
 | _=>None end.
Definition execute limit s x :=
 effects limit s x (released x) (fun d p text _=>
   selected (units (source (invoke limit d (deliveredEvent x)))) (IMEProgram.target p) (size text)).
Definition intended limit s x :=effects limit s x (owner x) (fun _ _ text _=>units text).

Lemma after_splice d p text pre:
 inRange (size (source d)) p->
 selected (units (source (outcome d p text pre))) (IMEProgram.target p) (size text)=units text.
Proof.
 intro L. pose proof (@exact_capture p (units (source d)) (units text) L) as C.
 unfold readBack in C. rewrite sub_plus in C.
 unfold outcome. cbn [placeDraft source currentEnd textOf replace].
 unfold replaceBoth in *.
 set (s:=source d) in *.
 pose proof (SourceRows.valid_splice s (IMEProgram.start p) (deleted p) EmptyString) as A.
 change (units (spliceString s (IMEProgram.start p) (deleted p) EmptyString)=
         splice (units s) (IMEProgram.start p) (deleted p) []) in A.
 rewrite <-A in C |- *.
 set (middle:=spliceString s _ _ _) in *.
 pose proof (SourceRows.valid_splice middle (IMEProgram.target p) (erased p) text) as B.
 unfold spliceString in B at 1.
 rewrite B. exact C.
Qed.

Theorem issued limit s x:execute limit s x=intended limit s x.
Proof.
 unfold execute,intended. rewrite current_owner,deliveries.
 unfold effects. cbv zeta.
 destruct (asEvent x) as [| | | | | | | | |delta n v pre| | | | | | | |];try reflexivity.
 destruct (permitted _ _);[|reflexivity].
 set (d:=stateAt _ _ _).
 destruct (Nat.leb (size (source d)) limit) eqn:L;[|reflexivity].
 destruct (resolve _ _ _ _ _ _ _) as [p|] eqn:R;[|reflexivity].
 destruct (safeCuts _ _ _ _ _) eqn:S;[|reflexivity].
 assert (V:validCommit limit d delta n v pre p).
 { apply le_bool in L. split;[exact L|]. split;[|exact S].
   exact (proj1 (admissible _ _ _ _ _ _ L) R). }
 assert (U:inRange (size (source d)) p).
 { apply le_bool in L. exact (@regions _ _ _ _ _ _ _ _ L R). }
 destruct v as [|ch rest] eqn:E.
 - destruct (erased p) eqn:N;[reflexivity|].
   assert (NN:erased p<>0) by congruence.
   rewrite (proj1 (proj2 (commit_after_previews limit d delta n _ pre p
                         (provisional x) V (or_intror NN)))). now rewrite after_splice.
 - assert (W:v<>EmptyString) by congruence. rewrite E in W.
   rewrite (proj1 (proj2 (commit_after_previews limit d delta n _ pre p
                      (provisional x) V (or_introl W)))). now rewrite after_splice.
Qed.

Theorem kept limit s x out:intended limit s x=Some out->IntentTape.frames out=IntentTape.frames s.
Proof.
 unfold intended,effects,clipAt,option_map. cbv zeta.
 repeat match goal with
 | |-context [match ?x with _=>_ end]=>destruct x eqn:?;cbn [option_map];try discriminate
 | |-context [if ?b then _ else _]=>destruct b eqn:?;try discriminate
 end;now injection 1 as <-.
Qed.

(* For a split notification, the range between the selected text and
   the relative removal is outside both grants. Read it back through
   the native notification decoder in the same coordinate system. *)
Definition readSplit old p written :=
 forall l x gap y r,
 old=l++x++gap++y++r ->
 0<length gap ->
 ((p=plan (length (l++x++gap)) (length y) (length l) (length x) /\ 0<length y) \/
  (p=plan (length l) (length x) (length (l++gap)) (length y) /\ 0<length x)) ->
 let expected:=replaceBoth old p written in
 QtComposition.observeMiddle old expected p (length gap+length written)=expected.
Lemma correctSplit old p written :readSplit old p written.
Proof.
 intros l x gap y r -> G [[-> S]|[-> S]];cbv zeta.
 - rewrite left_grants. now apply QtComposition.left_replacement.
 - rewrite right_grants. now apply QtComposition.right_replacement.
Qed.

(* A provisional area belongs to the display, not the object tape. On
   the line containing the insertion, no provisional column may address
   an object. Reshaping the row must keep all real object coordinates. *)
Definition rowLookup b width pos n i :=
 if Nat.eqb b i then Some (PreeditPosition.block b width (Some (pos,n))) else None.
Definition hit b width pos n col :=
 PreeditPosition.original (rowLookup b width pos n) (b+col) col.
Definition logicalHits d draft :=
 forall b width pos, b+pos=lowerEdge (origin (attentionAt d)) (caret (attentionAt d)) ->
 pos<=width -> b+width<=size (source d) ->
 let n:=size draft in
 (forall j,j<n->hit b width pos n (pos+j)=None) /\
 (forall i k,i<width->
    hit b width pos n (PreeditPosition.visible (Some (pos,n)) i true)=
    hit b width pos k (PreeditPosition.visible (Some (pos,k)) i true)).
Lemma correctHits d draft:logicalHits d draft.
Proof.
 intros b width pos _ _ _ n.
 assert (row:forall len,rowLookup b width pos len b=
                    Some (PreeditPosition.block b width (Some (pos,len)))).
 { intro len. unfold rowLookup. now rewrite self_equal. }
 split.
 - intros j J. exact (PreeditObject.no_temporary_owner _ _ _ _ _ _ (row n) J).
 - intros i k I. exact (PreeditObject.independent_of_growth _ _ _ _ _ _ _ _ (row n) (row k) I).
Qed.

(* The history endpoint and the typing attributes must follow the
   logical selection, including when a focus transition supplies the
   final event. Invalid cuts, provisional events and actual writes have
   different effects. No caller chooses a successful plan. *)
Definition stable d t :=
 currentEnd t=currentEnd d /\ undoStack t=undoStack d /\
 redoStack t=redoStack d /\ clip t=clip d.
Definition actionEffect cap d delta n v pre :=
 let next:=invoke cap d (InputMethodCommit delta n v pre) in
 ((forall plan,~validCommit cap d delta n v pre plan) /\ next=d) \/
 exists p,validCommit cap d delta n v pre p /\
 match v,erased p with
 | EmptyString,0=>next=placeDraft d pre /\ stable d next
 | _,_=>readSplit (units (source d)) p (units v) /\
        next=outcome d p v pre /\ currentEnd (invoke cap next StepBack)=currentEnd d /\
        invoke cap (invoke cap next StepBack) StepForward=placeDraft next EmptyString end.
Theorem dispatchEffect cap d delta n v pre updates:
 actionEffect cap d delta n v pre /\
 selection (update (previews updates (overlay (attentionAt d) None)) true false)=attentionAt d.
Proof.
 split;[|unfold attentionAt;rewrite any_projection;reflexivity].
 unfold actionEffect. cbv zeta.
 assert (cases:(forall p,~validCommit cap d delta n v pre p) \/
                exists p,validCommit cap d delta n v pre p).
 { destruct (Nat.leb (size (source d)) cap) eqn:L.
   - apply le_bool in L.
     destruct (resolve cap (size (source d)) (focused d) delta n (size v) (size pre)) as [p|] eqn:R.
     + destruct (safeCuts (source d) (start p) (deleted p) (target p) (erased p)) eqn:S.
       * right;exists p;split;[exact L|]. split;[|assumption]. exact (proj1 (admissible _ _ _ _ _ _ L) R).
       * left;intros q [_ [C K]]. apply (proj2 (admissible _ _ _ _ _ _ L)) in C.
         rewrite R in C;injection C as <-;congruence.
     + left;intros q [_ [C _]]. apply (proj2 (admissible _ _ _ _ _ _ L)) in C. congruence.
   - left;intros q [B _]. apply le_bool in B. congruence. }
 destruct cases as [N|[p V]].
 - left;split;[exact N|now apply invalid].
 - right;exists p;split;[exact V|].
   destruct v as [|ch t] eqn:E.
   + destruct (erased p) as [|more] eqn:Y.
     * assert (X:n=Offset 0).
       { destruct V as [_ [[_ [Z _]] _]];congruence. }
       subst n. split;[now apply (@temporary cap d delta pre p)|apply cancel].
     * assert (X:erased p<>0) by congruence.
       split;[apply correctSplit|]. exact (proj2 (commit_after_previews _ _ _ _ _ _ _ updates V (or_intror X))).
   + assert (X:v<>EmptyString) by congruence. rewrite E in X.
     split;[apply correctSplit|]. exact (proj2 (commit_after_previews _ _ _ _ _ _ _ updates V (or_introl X))).
Qed.
Definition history cap s x :=
 let d:=stateAt s x (owner x) in
 match deliveredEvent x with
 | InputMethodCommit delta n v pre=>logicalHits d pre /\ actionEffect cap d delta n v pre
 | _=>False end.
Theorem replayHistory cap s x:history cap s x.
Proof.
 unfold history;rewrite deliveries. unfold asEvent. destruct (channel x);
  split;auto using correctHits.
 all:exact (proj1 (dispatchEffect _ _ _ _ _ _ (provisional x))).
Qed.
