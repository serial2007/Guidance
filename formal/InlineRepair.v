(* MD4C observations may change after an edit. Never retain a damaged
   endpoint just because the surrounding parser span still has the same
   name or length. Connect the observed syntax to the actual scope sweep. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Rendering StringEditor InlineProgram InlineScope
               ScopeProgram ScopeNative.
Set Implicit Arguments.

(* Record the actual closing row supplied by the span stack, including
   arbitrarily many nested inline objects with their own endpoints. *)
Definition outer mark nested stop :=
  Wrap mark (Sequence (Ink 0) (Sequence nested (Ink (S stop)))).
Theorem outer_endpoint mark nested stop :
  snd (replay (events (outer mark nested stop)) [] []) =
      expected nested ++ [(0,S stop)].
Proof.
  rewrite nested_callbacks. unfold outer.
  cbn [snd app expected boundsOf]. rewrite nil_append.
  now destruct (boundsOf nested) as [[x y]|].
Qed.

Definition lineUnit text fault peer := unitOf text false false false fault peer.
Definition plainRows := map (fun s=>lineUnit s false 0).
Definition reportRows fault := map (fun u=>(u,output fault u)).
Lemma within a : Nat.leb (S a) a=false.
Proof. induction a;[reflexivity|exact IHa]. Qed.
Lemma atEnd a : reach a 0=a.
Proof. unfold reach. now destruct a. Qed.
Lemma atStart a : reach 0 (S a)=S a.
Proof. reflexivity. Qed.
Lemma follows rows final residual :
  edge (plainRows rows++lineUnit final false 0::residual)=false.
Proof. destruct rows;reflexivity. Qed.

(* The actual pending list is published only after the last participating
   row. A fault in the final row contaminates the opener; once repaired,
   the old fault is gone, and no delay reaches unrelated later elements. *)
Lemma wait_to_close middle :
  forall i pending final fault rest,
    sweep i (i+length middle) false pending
      (plainRows middle++lineUnit final fault 0::rest)=
    reportRows fault (pending++plainRows middle++[lineUnit final fault 0])++
      sweep (S (i+length middle)) 0 false [] rest.
Proof.
  induction middle as [|s xs IH];intros i p final fault rest.
  - cbn [length plainRows map app sweep]. rewrite <-plus_n_O.
    unfold stopAt,cut. rewrite atEnd,leb_refl. destruct (edge rest);reflexivity.
  - change (sweep i (i+S (length xs)) false p
       (lineUnit s false 0::plainRows xs++lineUnit final fault 0::rest)=
       reportRows fault (p++lineUnit s false 0::plainRows xs++[lineUnit final fault 0])++
       sweep (S (i+S (length xs))) 0 false [] rest).
    cbn [sweep]. rewrite <-plus_n_Sm.
    assert (skip:stopAt i (S (i+length xs)) (lineUnit s false 0)
                            (plainRows xs++lineUnit final fault 0::rest)=false).
    { unfold stopAt,cut. rewrite atEnd.
      replace (edge (plainRows xs++lineUnit final fault 0::rest)) with false by
        (destruct xs;reflexivity).
      change (Nat.leb (S (i+length xs)) i=false).
      destruct (Nat.leb (S (i+length xs)) i) eqn:E;[|reflexivity].
      pose proof (leb_chain _ _ _ (le_plus (S i) (length xs)) E) as C.
      now rewrite within in C. }
    rewrite skip,atEnd. change (S (i+length xs)) with (S i + length xs).
    change (orb false (damaged (lineUnit s false 0))) with false.
    now rewrite IH,<-app_assoc.
Qed.

Definition group head middle tail bad :=
  lineUnit head false (S (length middle))::
  plainRows middle++[lineUnit tail bad 0].
Definition layout head middle tail bad rest :=
  sweep 0 0 false [] (group head middle tail bad++rest).
Theorem linked_result head middle tail bad rest :
  layout head middle tail bad rest =
  reportRows bad (group head middle tail bad)++
         sweep (S (S (length middle))) 0 false [] rest.
Proof.
  unfold layout,group. cbn [app sweep]. rewrite <-app_assoc. cbn [app].
  assert (skip:stopAt 0 0 (lineUnit head false (S (length middle)))
               (plainRows middle++lineUnit tail bad 0::rest)=false).
  { destruct middle;reflexivity. }
  rewrite skip. exact (wait_to_close middle 1 [lineUnit head false (S (length middle))] tail bad rest).
Qed.
Lemma first_visible c s bad peer :
  output bad (lineUnit (c::s) false peer)=bad.
Proof. destruct bad;reflexivity. Qed.
Lemma cleared xs :
  map (@snd Unit bool) (reportRows false xs)=map (fun _=>false) xs.
Proof.
  induction xs as [|u xs IH];[reflexivity|].
  unfold reportRows in *. cbn [map snd]. now rewrite IH.
Qed.

(* A literal opener left by the external recognizer has a concrete
   residual event. Strong, emphasis, strike and underline share the
   spelling rule. The unmatched bracket in either label is observable
   independently of any punctuation in the label. *)
Definition missing k :=
  match k with
  | Emphasis=>literalFault 42 1 0 false true false
  | Strong=>literalFault 42 2 0 false true false
  | Strike=>literalFault 126 2 0 false true false
  | Underline=>literalFault 95 1 1 false true false
  | CodeSpan=>rawFault [96]
  | Link=>unfinishedLabel (brackets [91] 0) false
  | Image=>rawFault (33::91::[])
  end.
Theorem every_opener k : missing k=true.
Proof. destruct k;reflexivity. Qed.

(* Report the opener in the damaged state and clear every earlier E in
   the same range when the missing marker is consumed. The remaining
   scanner work is literally the same, not just of the same length. *)
Theorem repair_connected enclosing nested lost h head middle old fixed rest :
  let extent:=length middle in
  let done:=sweep (S (S extent)) 0 false [] rest in
  let restored:=group (h::head) middle fixed false in
  snd (replay (events (outer enclosing nested extent)) [] [])=
      expected nested++[(0,S extent)] /\
  layout (h::head) middle old (missing lost) rest =
      (lineUnit (h::head) false (S extent),true)::
          reportRows true (plainRows middle++[lineUnit old true 0])++done /\
  layout (h::head) middle fixed false rest=reportRows false restored++done /\
  map (@snd Unit bool) (reportRows false restored)=map (fun _=>false) restored.
Proof.
  intros extent done restored. rewrite every_opener,!linked_result.
  split;[apply outer_endpoint|].
  split;[reflexivity|]. split;[reflexivity|apply cleared].
Qed.
Print Assumptions repair_connected.
(* MD_TEXT_NORMAL over the whole trimmed row. EmptyDefinition is the
   exact standalone-condition branch from InlineRows::text. A consumed
   definition, unlike an unresolved definition, has no such event.
   MD4C still decides which events are delivered. *)
Definition endsDefinition (s:Text) :=
  match stripStart (93::58::[]) (skipn (length s-2) s) with
  | Some []=>true | _=>false end.
Definition beginsDefinition (s:Text) :=
  match s with []=>false | c::_=>Nat.eqb c 91 end.
Definition wholeLiteral (s:Text) :=
  unfinishedLabel (brackets s 0)
    (orb (definitionFault true (beginsDefinition s) (endsDefinition s) true true)
         (rawFault s)).
Definition noLiteral := unfinishedLabel (brackets [] 0) (rawFault []).
Definition referenceLabel name := 91::name++93::58::[].
Lemma missing_destination name : wholeLiteral (referenceLabel name)=true.
Proof.
  assert (D: endsDefinition (referenceLabel name)=true).
  { change (endsDefinition ((91::name)++(93::58::[]))=true).
    unfold endsDefinition. rewrite length_app,comm.
    change (match stripStart (93::58::[]) (skipn ((2+length (91::name))-2)
       ((91::name)++93::58::[])) with Some []=>true | _=>false end=true).
    now rewrite sub_plus,drop_prefix. }
  unfold wholeLiteral. rewrite D. reflexivity.
Qed.

Lemma one_row source bad i rest :
  sweep i 0 false [] (lineUnit source bad 0::rest)=
  (lineUnit source bad 0,output bad (lineUnit source bad 0))::sweep (S i) 0 false [] rest.
Proof.
  cbn [sweep]. unfold stopAt,cut.
  replace (reach 0 (last (lineUnit source bad 0))) with 0 by reflexivity.
  destruct (edge rest); reflexivity.
Qed.
Lemma no_residual i fragments :
  forall rest,
    sweep i 0 false [] (plainRows fragments++rest)=
    reportRows false (plainRows fragments) ++ sweep (length fragments+i) 0 false [] rest.
Proof.
  revert i. induction fragments as [|x xs IH];intros i rest;[reflexivity|].
  cbn [plainRows map app length]. fold (plainRows xs).
  rewrite one_row,IH,<-plus_n_Sm. reflexivity.
Qed.

(* Construct all hidden observations from raw rows. The proposals can
   contain unrelated transforms, including markers from other parsers. *)
Definition hiddenFields (f:Text->Text) (xs:list Text) :=
  map (fun x=>line x (f x) false false) xs.
Lemma hidden_fields f xs :
  invisible (hiddenFields f xs) /\ map InlineScope.raw (hiddenFields f xs)=xs.
Proof.
  induction xs as [|x xs [I R]];[now split|].
  change ((true=true /\ invisible (hiddenFields f xs)) /\
          x::map InlineScope.raw (hiddenFields f xs)=x::xs). now rewrite R.
Qed.
Lemma definition_guard f name body previous :
  let rows:=referenceLabel name::body in
  prepareRun previous (hiddenFields f rows)=rows.
Proof.
  intro data. destruct (hidden_fields f data) as [I R].
  unfold prepareRun. rewrite untouched;[exact R|exact I|].
  change (orb (labels false (line (referenceLabel name) (f (referenceLabel name)) false false
        ::hiddenFields f body)) (targetOf previous)=true).
  pose proof (labels_anywhere [] (91::name) [] (hiddenFields f body)
      false (f (referenceLabel name)) false false) as C.
  change (labels false (line (referenceLabel name) (f (referenceLabel name)) false false
            ::hiddenFields f body)=true) in C.
  now rewrite C.
Qed.

(* Whole-row definition immediately before an untouched suffix. Adding
   the destination and any continuation title rows advances the suffix
   rank by exactly the inserted count. The hidden text itself is kept
   by the preparation pass, with no parser marker in a destination. *)
Theorem repair_definition previous name target title f start rest :
  let label:=referenceLabel name in
  let delivered:=hiddenFields f (label::target::title) in
  let clean:=prepareRun previous delivered in
  let rawUnit:=lineUnit label (wholeLiteral label) 0 in
  sweep start 0 false [] (rawUnit::rest) =
    (rawUnit,true)::sweep (S start) 0 false [] rest /\
  clean=label::target::title /\
  sweep start 0 false [] (plainRows clean++rest) =
    reportRows noLiteral (plainRows (label::target::title)) ++
    sweep (S (S (length title+start))) 0 false [] rest /\
  map (@snd Unit bool) (reportRows noLiteral (plainRows clean)) =
    map (fun _=>false) (plainRows clean).
Proof.
  intros label delivered clean rawUnit.
  assert (E:clean=label::target::title) by apply definition_guard.
  rewrite E. split.
  - unfold rawUnit. rewrite one_row. unfold label. rewrite missing_destination. reflexivity.
  - split;[reflexivity|]. split;[exact (no_residual start (label::target::title) rest)|apply cleared].
Qed.

(* A link/image opener and an incomplete destination are independent
   ways to produce a repair row. The latter need not contain any unmatched
   square bracket. Comments, escaped events and links accepted by MD4C
   never enter the residual, so clearing that residual clears this E. *)
Lemma destination_anywhere before after :
  rawFault (before++93::40::after)=true /\ rawFault (before++33::91::after)=true.
Proof.
  induction before as [|c tail [A B]];[now split|].
  cbn [app rawFault]. rewrite A,B.
  assert (T:forall b,orb b true=true) by (intros [];reflexivity).
  now rewrite !T.
Qed.
Theorem replace_link name before after early fresh i rest :
  let missing:=before++93::40::after in
  let old:=lineUnit (early::missing) (wholeLiteral (early::missing)) 0 in
  let next:=lineUnit (early::fresh) noLiteral 0 in
  let command:=splice (early::missing) 1 (length missing) fresh in
  command=early::fresh /\
  sweep i 0 false [] (old::rest)=(old,true)::sweep (S i) 0 false [] rest /\
  sweep i 0 false [] (next::rest)=(next,false)::sweep (S i) 0 false [] rest /\
  wholeLiteral (referenceLabel name)=true.
Proof.
  intros missing old next command. split.
  - pose proof (write_exact [early] missing [] fresh) as A. now rewrite !nil_append in A.
  - unfold old,next. rewrite !one_row. split.
    + assert (F:rawFault (early::missing)=true) by
        exact (proj1 (destination_anywhere (early::before) after)).
      unfold wholeLiteral. rewrite F. destruct (definitionFault _ _ _ _ _); reflexivity.
    + split;[reflexivity|apply missing_destination].
Qed.
Print Assumptions repair_definition.
Print Assumptions replace_link.

(* The outer close is the last pair emitted, regardless of the number or
   order of nested marks. Obtain the right edge from this event instead
   of taking its intended rank as a separate argument to the update. *)
Fixpoint finalPair (xs:list Span) : Span :=
  match xs with []=>(0,0) | e::tail=>match tail with []=>e | _=>finalPair tail end end.
Lemma final_app xs p : finalPair (xs++[p])=p.
Proof.
  induction xs as [|x xs IH];[reflexivity|].
  destruct xs;[reflexivity|exact IH].
Qed.
Definition lastEdge tag content middle :=
  snd (finalPair (snd (replay (events (outer tag content (length (middle:list Text)))) [] []))).
Definition observedGroup tag content head middle tail residual :=
  let marked:=match residual with Some k=>missing k | None=>noLiteral end in
  lineUnit head false (reach 0 (lastEdge tag content middle))::
  plainRows middle++[lineUnit tail marked 0].
Theorem event_to_sweep tag nested head middle old fresh lost suffix :
  let prior:=observedGroup tag nested head middle old (Some lost) in
  let now:=observedGroup tag nested head middle fresh None in
  let after:=sweep (S (S (length middle))) 0 false [] suffix in
  sweep 0 0 false [] (prior++suffix)=reportRows true prior++after /\
  sweep 0 0 false [] (now++suffix)=reportRows false now++after /\
  map (@snd Unit bool) (reportRows false now)=map (fun _=>false) now.
Proof.
  cbn zeta. unfold observedGroup,lastEdge.
  rewrite outer_endpoint,final_app. cbn [snd].
  rewrite atStart,every_opener. split.
  - exact (linked_result head middle old true suffix).
  - split;[exact (linked_result head middle fresh false suffix)|apply cleared].
Qed.
Print Assumptions event_to_sweep.
