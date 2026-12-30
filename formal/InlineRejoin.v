(* Rejoin a formerly literal E range, from its physical source slice to the
   scope sweep. MD4C callbacks and folded tag names are the parser boundary.
   No predicate assumes a cleared E, a matched endpoint, or a saved layout. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Rendering StringEditor
  ScopeProgram ScopeNative Scopes RepairKernel RecoveryProgram Recovery
  RowIntervals RetainedRows InlineProgram InlineScope InlineRepair StyleRepair.
Set Implicit Arguments.

(* Keep each LF with the preceding owner. Splitting the tail independently
   admits arbitrary pasted lines, including the final empty line. *)
Definition terminated (s:Text) := s++[LF].
Fixpoint frontRows (xs:list Text) :=
  match xs with []=>[] | x::rest=>
    match rest with []=>[] | _=>terminated x::frontRows rest end end.
Fixpoint endRow (xs:list Text) :=
  match xs with []=>[] | x::rest=>
    match rest with []=>x | _=>endRow rest end end.
Definition beforeLast s := frontRows (physical s).
Definition finalText s := endRow (physical s).
Lemma recover_tail s :
  flat_map (fun x=>x) (beforeLast s) ++ finalText s=s.
Proof.
  unfold beforeLast,finalText,physical.
  pose proof (every_unit_covered s) as H.
  destruct (EditRender.split s) as [x xs]. transitivity (flatten (rows x xs));[|exact H].
  clear H. cbn [headRow tailRows]. revert x. induction xs as [|y ys IH]; intro x.
  - cbn [frontRows endRow flat_map app headRow tailRows flatten]. now rewrite nil_append.
  - change ((terminated x++flat_map (fun t=>t) (frontRows (y::ys)))++endRow (y::ys)=
            x++LF::flatten (rows y ys)).
    unfold terminated. rewrite <-app_assoc,IH,<-app_assoc. reflexivity.
Qed.

Lemma plain_payload xs :
  flat_map ScopeNative.raw (plainRows xs)=flat_map (fun x=>x) xs.
Proof. induction xs;[reflexivity|]. cbn [plainRows map flat_map] in *. now rewrite IHxs. Qed.
Lemma raw_cluster head middle tail bad :
  flat_map ScopeNative.raw (group head middle tail bad) =
  head++flat_map (fun x=>x) middle++tail.
Proof.
  unfold group. cbn [flat_map ScopeNative.raw lineUnit].
  f_equal. induction middle as [|x xs IH].
  - cbn [plainRows map app flat_map ScopeNative.raw lineUnit]. apply nil_append.
  - cbn [plainRows map app flat_map ScopeNative.raw lineUnit] in *. rewrite IH. apply app_assoc.
Qed.

(* Scope structure is stronger than equal per-line booleans. No intervening
   line is split out, and no later table, paragraph or E is appended. *)
Lemma linked_tail middle : forall i final fault rest,
  blocks i (i+length middle) (plainRows middle++lineUnit final fault 0::rest)=
  (plainRows middle++[lineUnit final fault 0])::blocks (S (i+length middle)) 0 rest.
Proof.
  induction middle as [|x xs IH]; intros i final fault rest.
  - cbn [plainRows map app blocks length]. rewrite <-plus_n_O.
    unfold stopAt,cut. rewrite atEnd,leb_refl. destruct (edge rest);reflexivity.
  - change (blocks i (i+S (length xs)) (lineUnit x false 0::plainRows xs++lineUnit final fault 0::rest)=
     (lineUnit x false 0::plainRows xs++[lineUnit final fault 0])::blocks (S (i+S (length xs))) 0 rest).
    cbn [blocks]. rewrite <-plus_n_Sm.
    assert (N: stopAt i (S (i+length xs)) (lineUnit x false 0)
                    (plainRows xs++lineUnit final fault 0::rest)=false).
    { unfold stopAt,cut. rewrite atEnd.
      replace (edge (plainRows xs++lineUnit final fault 0::rest)) with false by (destruct xs;reflexivity).
      change (Nat.leb (S (i+length xs)) i=false).
      destruct (Nat.leb _ _) eqn:E;[|reflexivity].
      pose proof (leb_chain _ _ _ (le_plus (S i) (length xs)) E) as C.
      now rewrite within in C. }
    rewrite N,atEnd. change (S (i+length xs)) with (S i+length xs). now rewrite IH.
Qed.
Theorem linked_structure head middle tail bad rest :
  let g:=group head middle tail bad in
  blocks 0 0 (g++rest)=g::blocks (S (S (length middle))) 0 rest.
Proof.
  unfold group. cbn [app blocks]. rewrite <-app_assoc. cbn [app].
  assert (N:stopAt 0 0 (lineUnit head false (S (length middle)))
             (plainRows middle++lineUnit tail bad 0::rest)=false).
  { destruct middle;reflexivity. }
  rewrite N. change (reach 0 (last (lineUnit head false (S (length middle))))) with (1+length middle).
  now rewrite (linked_tail middle 1).
Qed.

Definition joined head payload bad (g rest:list Unit) :=
  let next:=S (S (length (beforeLast payload))) in
  blocks 0 0 (g++rest)=g::blocks next 0 rest /\
  parseUnits (g++rest)=reportRows bad g++sweep next 0 false [] rest /\
  flat_map spelling (protectAll (parseUnits g))=head++payload /\
  (bad=false -> map (@snd Unit bool) (reportRows bad g)=map (fun _=>false) g).
Lemma join_cluster head payload bad rest :
  joined head payload bad (group head (beforeLast payload) (finalText payload) bad) rest.
Proof.
  unfold joined. split;[apply linked_structure|].
  split;[apply linked_result|]. split.
  - now rewrite every_overlay,raw_cluster,recover_tail.
  - intro E. subst bad. apply cleared.
Qed.

(* The original edit changes only the selected bytes in the last operand.
   The physical row count can shrink or grow. The reopened scanner receives
   a slice of the streamed file, not the old fragment or its previous end. *)
Definition transition (scan:Text->list Unit) head prefix before removed after suffix inserted cuts rest :=
  let context:=prefix++head++before in
  let src:=context++removed++(after++suffix) in
  let changed:=EditRender.edit (history [] src [])
                (EditRender.Replace (length context) (length removed) inserted) in
  let payload:=before++inserted++after in
  let again:=selected (readFile (pieces cuts (now changed))) (length (prefix++head)) (length payload) in
  now changed=(prefix++head)++payload++suffix /\
  now (undo changed)=src /\ redo (undo changed)=changed /\
  again=payload /\
  blocks 0 0 (scan again++rest)=blocks 0 0 (scan payload++rest) /\
  parseUnits (scan again++rest)=parseUnits (scan payload++rest).
Lemma write_reopen scan head prefix before removed after suffix inserted cuts rest :
  transition scan head prefix before removed after suffix inserted cuts rest.
Proof.
  unfold transition. cbn zeta.
  assert (B:forall l x r:Text,Nat.leb (length l+length x) (length (l++x++r))=true).
  { intros. rewrite !length_app,assoc. apply le_plus. }
  cbn [edit now]. rewrite B. cbn [now push undo redo]. rewrite write_exact,read_pieces.
  split;[now rewrite !app_assoc|].
  split;[reflexivity|]. split;[reflexivity|].
  replace ((prefix++head++before)++inserted++after++suffix)
     with ((prefix++head)++(before++inserted++after)++suffix) by now rewrite !app_assoc.
  rewrite copy_exact. repeat split.
Qed.

Definition spanRows tag nested head residual payload :=
  observedGroup tag nested head (beforeLast payload) (finalText payload) residual.
Lemma span_exact tag nested head residual payload :
  spanRows tag nested head residual payload=
  group head (beforeLast payload) (finalText payload)
     (match residual with Some k=>missing k | None=>noLiteral end).
Proof.
  unfold spanRows,observedGroup,lastEdge. rewrite outer_endpoint,final_app. reflexivity.
Qed.
Theorem inline_leave_reopen tag nested lost h head prefix before removed after suffix inserted cuts rest :
  let opening:=h::head in
  let prior:=before++removed++after in
  let payload:=before++inserted++after in
  let original:=spanRows tag nested opening (Some lost) prior in
  let scan:=spanRows tag nested opening None in
  let count:=length (scan payload) in
  joined opening prior true original rest /\
  revisit (stationary false) true false 0 0 0 false true count=Wait /\
  revisit (returned false) true false 0 0 0 false true count=Wait /\
  revisit (deliveredEvent false false) true false 0 0 0 false false count=Install /\
  joined opening payload false (scan payload) rest /\
  transition scan opening prefix before removed after suffix inserted cuts rest.
Proof.
  intros opening prior payload original scan count.
  split;[unfold original; rewrite span_exact,every_opener;apply join_cluster|].
  split;[reflexivity|]. split;[reflexivity|]. split;[apply group_recovered|].
  split;[unfold scan;rewrite span_exact; apply join_cluster|apply write_reopen].
Qed.

(* Folded tag names and attribute text are parser observations. Compute
   the one-based closing rank from the current physical rows. Extract
   the peer from the real tag stack and convert it back to zero-based. *)
Definition htmlOpen name payload :=
  tagRun 0 (tags [] [] []) (OpenTag name 1::Attribute 1 payload::[]).
Definition htmlClose name payload :=
  tagStep 0 (htmlOpen name payload)
      (EndTag name (S (S (length (beforeLast payload))))).
Definition htmlRows name head payload :=
  let result:=htmlClose name payload in
  let peer:=match links result with []=>0 | (_,stop)::_=>Nat.pred stop end in
  lineUnit head false peer::plainRows (beforeLast payload)++
       [lineUnit (finalText payload) (tagsMissing result) 0].
Theorem html_stack name payload :
  tagsMissing (htmlOpen name payload)=true /\
  htmlClose name payload =
    tags [] (if closedCss payload then [] else [1])
      [(1,S (S (length (beforeLast payload))))].
Proof.
  unfold htmlClose,htmlOpen. cbn [tagRun tagStep closesTag].
  assert (E:Nat.eqb name name=true) by (induction name;now cbn).
  destruct (closedCss payload);cbn [tagStep closesTag];rewrite E;now split.
Qed.
Lemma html_shape name head payload :
  htmlRows name head payload=
  group head (beforeLast payload) (finalText payload) (negb (closedCss payload)).
Proof.
  unfold htmlRows. rewrite (proj2 (html_stack name payload)).
  now destruct (closedCss payload).
Qed.

(* Every changed attribute is rescanned, including malformed replacements.
   A paired tag is not enough to clear a remaining CSS fault. *)
Theorem html_css_leave_reopen name head prefix before removed after suffix inserted cuts rest :
  let prior:=before++removed++after in
  let payload:=before++inserted++after in
  let scan:=htmlRows name head in
  let bad:=negb (closedCss payload) in
  let count:=length (scan payload) in
  tagsMissing (htmlOpen name prior)=true /\
  cssRun (cssRun (cssRun (Plain [] 0) before) inserted) after=
    cssRun (Plain [] 0) payload /\
  revisit (stationary false) true false 0 0 0 false bad count=Wait /\
  revisit (deliveredEvent false false) true false 0 0 0 false bad count=Install /\
  joined head prior (negb (closedCss prior)) (scan prior) rest /\
  joined head payload bad (scan payload) rest /\
  transition scan head prefix before removed after suffix inserted cuts rest.
Proof.
  intros prior payload scan bad count.
  split;[apply html_stack|].
  split;[unfold payload; now rewrite !css_join|].
  split;[reflexivity|]. split;[apply group_recovered|].
  split;[unfold scan; rewrite html_shape; apply join_cluster|].
  split;[unfold scan; rewrite html_shape; apply join_cluster|apply write_reopen].
Qed.

(* A constructive positive repair for every reachable unfinished CSS
   stack, plus the non-recoverable suffix case. No completion is inserted
   by rendering: these are possible explicit user edits. *)
Theorem close_attribute name head input rest :
  let st:=cssRun (Plain [] 0) input in
  let fixed:=input++completion st in
  match st with
  | Failed=>forall extra,joined head (input++extra) true (htmlRows name head (input++extra)) rest
  | _=>joined head fixed false (htmlRows name head fixed) rest
  end.
Proof.
  intros st fixed.
  assert (R:st<>Failed -> closedCss fixed=true).
  { intro N. unfold fixed,closedCss. rewrite css_join. fold st.
    rewrite supply;[reflexivity|apply css_invariant;split;[exact I|now left]|exact N]. }
  destruct st eqn:S.
  all: try (rewrite html_shape,R;[apply join_cluster|discriminate]).
  intro extra. rewrite html_shape. unfold closedCss. rewrite css_join.
  change (cssRun (Plain [] 0) input=Failed) in S.
  rewrite S,sticky. apply join_cluster.
Qed.
Print Assumptions linked_structure.
Print Assumptions inline_leave_reopen.
Print Assumptions html_css_leave_reopen.
Print Assumptions close_attribute.
