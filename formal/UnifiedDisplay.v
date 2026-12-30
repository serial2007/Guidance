(* One stability law for mixed source scopes. The model starts with a
   StringEditor.string, never a prevalidated Markdown tree. Scanner events
   are observations at the MD4C/regex boundary, not a rendered document.
   A snapshot may supply no events at all, overlapping events, unbalanced
   syntax, or a different event stream after every request.

   Each physical row is partitioned into contiguous ranges. Field lengths
   can be arbitrary: every unconsumed code unit stays in the last slice.
   There is no evidence argument for "correct final display". *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Rendering Rank Balance StringEditor DirectUpdate
  ContainerProgram ContainerScope ContainerRepairProgram ContainerRepair
  InlineProgram InlineScope MathProgram MathScope ScopeProgram ScopeNative Scopes
  ScopeBoundaries RecoveryProgram Recovery MathRepair InlineRepair.
Set Implicit Arguments.

(* A nested span contributes its actual rightmost dependency. Reference
   slots carry the detected destination and definition spelling, so a
   change to a nonlocal target can invalidate equal visible text. *)
Inductive Layer :=
 | GridField (column:nat) (format:Text)
 | CellCode
 | DisplayMath (dollar:bool) (slot prose:Text)
 | Element (barrier:nat) (matches:list Tag)
 | Declaration (body:Text)
 | RawBlock (ending blocked:bool)
 | Sheet (ending blocked:bool) (body:Text)
 | Reference (label target:Text) (unresolved:bool)
 | Inline (mark:Mark) (incomplete:bool)
 | Continuation (levels:list nat)
 | Literal (value:Text)
 | Attribute (value:Text).
Record SpanFact := fact { layer:Layer; through:nat }.
Definition cellLayer f :=
 match layer f with GridField _ _ => true | _=>false end.
Definition protectedLayer f := match layer f with CellCode=>true | _=>false end.
Definition structural f :=
 match layer f with
 | Element barrier matches =>
    match unfinished (tagRun barrier (tags [] [] []) matches) with []=>false | _=>true end
 | Declaration body => negb (closedCss body)
 | RawBlock ending blocked => negb (ownsStyle ending blocked)
 | Sheet ending blocked body => negb (andb (ownsStyle ending blocked) (closedCss body))
 | _=>false
 end.
Definition localFault spaces f :=
 match layer f with
 | DisplayMath dollar suffix prose => MathRepair.fault spaces dollar true suffix prose
 | Reference _ _ bad | Inline _ bad => bad
 | Literal value => wholeLiteral value
 | _=>false
 end.
Definition anyLayer (p:SpanFact->bool) (fs:list SpanFact) :=
 fold_right (fun f b=>orb (p f) b) false fs.
Definition extent (fs:list SpanFact) :=
 fold_right (fun f k=>reach k (through f)) 0 fs.

Record Cut := cutAt { count:nat; scope:list SpanFact }.
Record TraceRow := observations { fields:list Cut; remaining:list SpanFact }.
Definition blankTrace := observations [] [].
Definition unitFor spaces role_ text facts :=
 let cell:=anyLayer cellLayer facts in
 let opaque:=anyLayer protectedLayer facts in
 fenceUnit (row text (if opaque then Code else role_)) cell
   (anyLayer structural facts) (anyLayer (localFault spaces) facts) (extent facts).
Fixpoint fieldUnits spaces role_ text cuts rest :=
 match cuts with
 | [] => [unitFor spaces role_ text rest]
 | c::cs => unitFor spaces role_ (firstn (count c) text) (scope c)::
            fieldUnits spaces role_ (skipn (count c) text) cs rest
 end.
Fixpoint rowUnits spaces (rs:list Row) (trace:list TraceRow) :=
 match rs with
 | []=>[]
 | r::rs' =>
    let '(t,tail):= match trace with []=>(blankTrace,[]) | x::xs=>(x,xs) end in
    fieldUnits spaces (role r) (original r) (fields t) (remaining t) ::
    rowUnits spaces rs' tail
 end.
Definition rowsOf spaces source trace :=
 rowUnits spaces (decideRows spaces beginScope (physical source)) trace.
Definition inputOf spaces source trace :=
 flat_map (fun x=>x) (rowsOf spaces source trace).
Definition reconstruct (xs:list (list Unit)) :=
 match map (flat_map ScopeNative.raw) xs with
 | []=>[] | h::t=>flatten (rows h t) end.

Lemma payload_exact spaces k s facts :
 ScopeNative.raw (unitFor spaces k s facts)=s.
Proof. unfold unitFor. destruct (anyLayer protectedLayer facts), k;reflexivity. Qed.
Lemma field_cover spaces k cuts rest : forall text,
 flat_map ScopeNative.raw (fieldUnits spaces k text cuts rest)=text.
Proof.
 induction cuts as [|c cs IH];intro text;cbn [fieldUnits flat_map].
 - rewrite payload_exact. apply append_nil.
 - rewrite payload_exact,IH. apply take_drop.
Qed.
Lemma row_cover spaces rs : forall events,
 map (flat_map ScopeNative.raw) (rowUnits spaces rs events)=map original rs.
Proof.
 induction rs as [|r rs IH]; intros [|t ts];try reflexivity;
 cbn [rowUnits map];now rewrite field_cover,IH.
Qed.
Lemma fence_cover spaces xs : forall ctx,
 map original (decideRows spaces ctx xs)=xs.
Proof.
 induction xs as [|x xs IH];intro ctx;[reflexivity|].
 cbn [decideRows]. destruct (kind (ContainerProgram.scan ctx x));
 try destruct (fastClose _ _ _);cbn [map original];now rewrite IH.
Qed.
Theorem exact_source spaces s trace :
 reconstruct (rowsOf spaces s trace)=s.
Proof.
 unfold reconstruct,rowsOf. rewrite row_cover,fence_cover.
 pose proof (every_unit_covered s) as H. unfold physical. destruct (split s). exact H.
Qed.

(* The ordered input of resolve() is independent of the QTextDocument.
   The implementation sweeps the dirty range. The reference evaluates
   closed components separately, including their E propagation. *)
Definition currentPlan spaces s trace := parseUnits (inputOf spaces s trace).
Theorem no_lost_owner spaces s trace :
  owners (currentPlan spaces s trace)=inputOf spaces s trace /\
  flat_map spelling (protectAll (currentPlan spaces s trace))=
    flat_map ScopeNative.raw (inputOf spaces s trace).
Proof. split;[apply all_units|apply every_overlay]. Qed.


Definition independentPlan spaces s trace :=
 paintFirst false [] (blocks 0 0 (inputOf spaces s trace)).
Lemma snapshot_agrees spaces s trace :
 currentPlan spaces s trace=independentPlan spaces s trace.
Proof. apply joined_damage. Qed.

(* Actual damage width. The implementation can keep complete pieces on
   both sides, including original spellings without visible glyphs.
   The old and the new dependency graphs can be unrelated inside the
   changed interval. No assumption on an intact neighbouring paragraph. *)
Definition replaceWindow pre (old:list Unit) incoming post :=
 let '(front,l):=beforeRegion pre in
 let '(r,back):=afterRegion post in
 let from:=length pre+length old in
 let dest:=length pre+length incoming in
 parseUnits front ++
 sweep (length front) 0 false [] (l++incoming++moveRows from dest r) ++
 moveOutput from dest (sweep (from+length r) 0 false [] back).
Theorem window_matches_components pre old incoming post :
 let from:=length pre+length old in
 let dest:=length pre+length incoming in
 replaceWindow pre old incoming post=
 paintFirst false [] (blocks 0 0 (pre++incoming++moveRows from dest post)).
Proof.
 intros from dest. rewrite <-joined_damage. unfold replaceWindow.
 pose proof (arbitrary_splice pre old incoming post) as H.
 destruct (beforeRegion pre) as [front l], (afterRegion post) as [r back].
 exact (eq_sym (proj1 (proj2 (proj2 (proj2 H))))).
Qed.

(* A formerly visible E unit may be in a cell, a fence, an ordinary
   row, or a different component after the edit. After departure we use
   the delivered owner, never the old row count or its diagnostic. *)
Definition release grid_ (prior:bool) bad :=
 let verdict:=if prior then
        revisit (deliveredEvent grid_ true) bad false 1 2 1 true bad 1
      else install (deliveredEvent grid_ true) false bad 1 in
 showsRepair prior bad verdict.
Lemma settled_decision g was now : release g was now=now.
Proof. destruct g,was,now;reflexivity. Qed.
Fixpoint recover (old:list bool) (xs:list (Unit*bool)) :=
 match xs with
 | []=>[]
 | (u,d)::rest=>
    let '(prior,tail):=match old with []=>(false,[]) | h::t=>(h,t) end in
    (u,release (grid u) prior d)::recover tail rest
 end.
Theorem recover_any xs : forall old, recover old xs=xs.
Proof.
 induction xs as [|[u d] rest IH]; intros [|a b];try reflexivity;
 cbn [recover];now rewrite settled_decision,IH.
Qed.
Theorem error_recovers g flags :
 release g true (anyLayer structural flags)=false <->
 anyLayer structural flags=false.
Proof. now rewrite settled_decision. Qed.

(* All layers share the same join law. A conflicting inner layer may
   keep an E visible even after another was fixed. *)
Theorem overlay_recovers xs i :
  let was:=shown i (evidenceMasks Combined xs) in
  let remaining:=shown i (evidenceMasks Remaining xs) in
  let cleared:=shown i (evidenceMasks Additional xs) in
  forall g, (was=true /\ release g was remaining=false <->
            cleared=true /\ remaining=false) /\
            (remaining=true -> release g was remaining=true).
Proof.
 intros was remaining cleared g. rewrite settled_decision.
 split;[exact (proj1 (restored_iff xs i))|trivial].
Qed.

(* The frame includes the style stream and the actual E/glyph decisions.
   Changing a destination or CSS without changing glyphs therefore still
   changes the frame. Device font metrics are held fixed, as in Rendering. *)
Definition Annotation := (Role * list SpanFact)%type.
Fixpoint describe (rs:list Row) (trace:list TraceRow) : list Annotation :=
 match rs with
 | []=>[]
 | r::rs' =>
   let '(t,tail):=match trace with []=>(blankTrace,[]) | x::xs=>(x,xs) end in
   map (fun piece=>(role r,scope piece)) (fields t) ++
       (role r,remaining t)::describe rs' tail
 end.
Definition displayRole (u:Unit) (bad:bool) k :=
 if bad then ErrorRow else
 if code u then match k with Opening=>Opening | Closing=>Closing | _=>Code end
 else EditRender.Body.
Fixpoint layoutKeys c (xs:list (Unit*bool)) (styles:list Annotation) y n :=
 match xs with
 | []=>[]
 | (u,bad)::rest=>
    let '(k,fs,tail):=match styles with
      | []=>(EditRender.Body,[],[])
      | (k,fs)::tail=>(k,fs,tail) end in
    let r:=row (ScopeNative.raw u) (displayRole u bad k) in
    let next:=if sourceMode c then S n else if isCode r then S n else 1 in
    (key r y n,fs)::layoutKeys c rest tail (y+height c r) next
 end.
Definition PaintKey := (RowKey * list SpanFact)%type.
Definition paint c (k:PaintKey) := (paintRow c (fst k),snd k).
Definition keySame (a b:PaintKey) : {a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Definition keys spaces c s trace xs :=
 let syntax:=decideRows spaces beginScope (physical s) in
 layoutKeys c xs (describe syntax trace) 0 1.
Lemma field_count spaces k text cuts rest :
 length (fieldUnits spaces k text cuts rest)=length cuts+1.
Proof. revert text. induction cuts;intros;cbn;[reflexivity|now rewrite IHcuts]. Qed.
Lemma exact_labels spaces rs : forall trace,
 length (describe rs trace)=length (flat_map (fun x=>x) (rowUnits spaces rs trace)).
Proof.
 induction rs as [|r rs IH];intros [|h t];try reflexivity;
 cbn [describe rowUnits flat_map];rewrite !length_app,field_count,ScopeBoundaries.map_length;
 cbn [length];rewrite IH;now rewrite <-StringEditor.assoc.
Qed.
Theorem exact_layers spaces s trace :
 length (describe (decideRows spaces beginScope (physical s)) trace) =
 length (currentPlan spaces s trace).
Proof.
 rewrite (exact_labels spaces). unfold currentPlan,inputOf,rowsOf.
 set (xs:=inputOf spaces s trace). fold xs.
 pose proof (all_units xs) as H. apply (f_equal (@length Unit)) in H.
 unfold owners in H. now rewrite ScopeBoundaries.map_length in H.
Qed.
Record Screen := screen {
  blocksAtSource:list (list Unit);
  classifications:list (Unit*bool);
  tiles:list (PaintKey*(option Draw * list SpanFact))
}.
Definition openScreen spaces c s trace :=
 let plan:=independentPlan spaces s trace in
 screen (rowsOf spaces s trace) plan (EditRender.fresh paint c (keys spaces c s trace plan)).
Definition repaint spaces c s trace old :=
 let plan:=recover (masks (classifications old)) (currentPlan spaces s trace) in
 screen (rowsOf spaces s trace) plan
   (update paint keySame c (keys spaces c s trace plan) (tiles old)).
Theorem update_from_live spaces c s trace prev prevTrace :
 repaint spaces c s trace (openScreen spaces c prev prevTrace)=openScreen spaces c s trace.
Proof.
 unfold repaint. rewrite recover_any,snapshot_agrees.
 unfold openScreen. cbn [tiles]. now rewrite local_equals_fresh.
Qed.

Definition beginDocument s := document (snapshot s initialAttention) [] [] EmptyString None.
(* The observable callback stream is queried by the current string
   only. No trace, range, style, or old cache is passed to reopening.
   There is no agreement or validity hypothesis about a pair of scans.
   The interface, like font metrics in Config, must be deterministic.
   Both sides compute E, scope joins and recovery locally. *)
Section Host.
Variable observe : Text -> list TraceRow.
Variable spaces : nat -> bool.
Variable config : Rendering.Config.
Variable limit : nat.

Definition fromDisk (s:string) :=
 openScreen spaces config (units s) (observe (units s)).
Fixpoint applyInputs d v (commands:list Request) :=
 match commands with
 | []=>(d,v)
 | command::rest=>
   let d':=invoke limit d command in
   let next:=inputUnits d' in
   applyInputs d' (repaint spaces config next (observe next) v) rest
 end.
Lemma refinement commands : forall d,
 let target:=EditRender.run (send limit) d commands in
 applyInputs d (fromDisk (source d)) commands=(target,fromDisk (source target)).
Proof.
 induction commands as [|command rest IH]; intro d;[reflexivity|].
 cbn [EditRender.run applyInputs]. rewrite implemented_request.
 unfold fromDisk at 1. unfold inputUnits. rewrite update_from_live. apply IH.
Qed.
Theorem display_equals_reopen (s:string) commands cuts :
 let d:=beginDocument s in
 let live:=applyInputs d (fromDisk s) commands in
 let spec:=EditRender.run (send limit) d commands in
 let saved:=pieces cuts (inputUnits spec) in
 let reopened:=readString saved in
 fst live=spec /\ reopened=source spec /\
 reconstruct (blocksAtSource (snd live))=units reopened /\
 snd live=fromDisk reopened.
Proof.
 intros d live spec saved reopened.
 assert (R:reopened=source spec) by
    (unfold reopened,readString,saved,inputUnits;rewrite read_pieces;apply exact_string).
 assert (L:live=(spec,fromDisk (source spec))) by exact (refinement commands d).
 rewrite L,R. split;[reflexivity|]. split;[reflexivity|].
 split;[apply exact_source|reflexivity].
Qed.
End Host.
Print Assumptions display_equals_reopen.
Print Assumptions window_matches_components.
Print Assumptions no_lost_owner.
Print Assumptions overlay_recovers.

(* A closed CSS declaration on a stranded opener cannot be evidence
   that the whole sheet closed. A complete subsequent island retains its
   own local verdict, even when the previous component is damaged. *)
Lemma missing_sheet e crossed css :
 structural (fact (Sheet e crossed css) 0)=false <->
 e=true /\ crossed=false /\ closedCss css=true.
Proof. cbn [structural layer ownsStyle]. destruct e,crossed,(closedCss css);cbn;intuition discriminate. Qed.

Theorem sheet_cannot_consume_cell spaces prefix cell tail css row_ col_ attrs bad last :
 let opener:=unitFor spaces EditRender.Body (60::row_) [fact (Sheet true true css) 0] in
 let u:=unitOf cell false true false bad last in
 let style:=fact (GridField col_ attrs) last in
 cellLayer style=true /\
 parseUnits (prefix++opener::u::tail)=
   parseUnits (prefix++[opener])++(u,localVote u)::
      sweep (S (advance 0 (prefix++[opener]))) 0 false [] tail /\
 snd (solo opener)=true.
Proof.
 intros opener u style. split;[reflexivity|].
 split;[|reflexivity].
 pose proof (every_field (prefix++[opener]) u tail eq_refl) as H.
 rewrite solo_value,<-app_assoc in H. exact H.
Qed.
Theorem opaque_never_damaged spaces s facts :
 localVote (unitFor spaces Code s facts)=false.
Proof. unfold unitFor. destruct (anyLayer protectedLayer facts);reflexivity. Qed.

(* No glyph or alignment can authorize source rewriting. Expand the
   interpretation around an edit by any number of physical units on
   either side. The spelling is still produced by the inner splice.
   Both the old and new scope may include entire tables and fences. *)
Theorem analysis_only (l a x b r value:Text) :
 let src:=l++a++x++b++r in
 let pos:=length (l++a) in
 let next:=splice src pos (length x) value in
 next=l++a++value++b++r /\
 selected next (length l) (length (a++value++b))=a++value++b /\
 splice next pos (length value) x=src.
Proof.
 intros src pos next. unfold next,pos,src.
 rewrite (app_assoc l a),write_exact,write_exact.
 rewrite <-!app_assoc. split;[reflexivity|]. split;[|reflexivity].
 rewrite (app_assoc value b r),(app_assoc a (value++b) r). apply copy_exact.
Qed.
Print Assumptions exact_layers.
Print Assumptions sheet_cannot_consume_cell.
Print Assumptions analysis_only.

(* Matching is relative to the first observed structural token. The
   observation "has a close" alone is not sufficient. A close inside a
   fenced sample or another table field cannot discharge this opener. *)
Inductive BoundaryEvent := TextPart | CloseToken | NewOwner | Foreign.
Fixpoint matched events :=
 match events with
 | []=>ownsStyle false false
 | TextPart::rest=>matched rest
 | CloseToken::_=>ownsStyle true false
 | NewOwner::_=>ownsStyle false false
 | Foreign::_=>ownsStyle true true
 end.
Fixpoint padding n := match n with 0=>[] | S p=>TextPart::padding p end.
Theorem cannot_borrow n suffix :
 matched (padding n++NewOwner::suffix)=false /\
 matched (padding n++Foreign::suffix)=false /\
 matched (padding n++CloseToken::suffix)=true /\
 matched (padding n)=false.
Proof. induction n;[now repeat split|exact IHn]. Qed.
Theorem missing_end_visible spaces chr text trace following choice :
 let flags:=fact (RawBlock false choice) 0::trace in
 let culprit:=unitFor spaces EditRender.Body (chr::text) flags in
 anyLayer protectedLayer trace=false ->
 snd (solo culprit)=true /\
 snd (solo (unitFor spaces Code following flags))=false.
Proof.
 intros flags culprit H.
 unfold culprit,unitFor,flags. cbn [anyLayer fold_right protectedLayer layer orb].
 unfold anyLayer in H. rewrite H. now split.
Qed.
Theorem first_close_can_restore spaces chr rest :
 let u:=unitFor spaces EditRender.Body (chr::rest) [fact (RawBlock true false) 0] in
 release false true (snd (solo u))=false.
Proof. reflexivity. Qed.

Theorem field_after_repair spaces data column style others n :
 let flags:=fact (GridField column style) n :: others in
 let u:=unitFor spaces EditRender.Body data flags in
 let still:=orb (anyLayer structural others) (anyLayer (localFault spaces) others) in
 release true true (localVote u)=true <->
   data<>[] /\ anyLayer protectedLayer others=false /\ still=true.
Proof.
 intros flags u still. rewrite settled_decision. unfold u,flags,unitFor,still.
 cbn [anyLayer fold_right cellLayer protectedLayer layer structural localFault orb].
 unfold anyLayer.
 generalize (fold_right (fun f b=>orb (protectedLayer f) b) false others).
 generalize (fold_right (fun f b=>orb (structural f) b) false others).
 generalize (fold_right (fun f b=>orb (localFault spaces f) b) false others).
 intros [] [] [];destruct data;cbn;intuition discriminate.
Qed.

(* An unchanged glyph string does not justify retaining an entry with
   a different style, cell, target, or span endpoint. *)
Theorem different_evidence c k (a b:list SpanFact) old tail xs :
 a<>b ->
 update paint keySame c ((k,a)::xs) (((k,b),old)::tail) =
   ((k,a),paint c (k,a))::update paint keySame c xs tail.
Proof.
 intro H. cbn [update]. destruct (keySame (k,a) (k,b)) as [E|N].
 - injection E. contradiction.
 - reflexivity.
Qed.
Print Assumptions cannot_borrow.
Print Assumptions missing_end_visible.
Print Assumptions field_after_repair.
Print Assumptions different_evidence.
