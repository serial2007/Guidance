(* Detached re-reading of an edited repair range. RecoveryProgram follows
   Editor::noteLiteralEdit, leaveSourceLine and replaceSection. All checks
   before and after posting, including focus returning, are distinct. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor Rank Balance MathProgram ScopeProgram ScopeNative
   Scopes FieldProgram TableInput TableFrameProgram TableFrame RepairKernel RecoveryProgram.
Set Implicit Arguments.
Definition deliveredEvent grid single :=
  event true single false true false grid false false true true false.
Definition stationary grid :=
  event true true true true false grid false false true true false.
Definition returned grid :=
  event true true false true true grid false false true true false.

Theorem hold_until_leave grid bad pair tables rows cols one role count :
  revisit (stationary grid) bad pair tables rows cols one role count=Wait /\
  revisit (returned grid) bad pair tables rows cols one role count=Wait.
Proof. split;reflexivity. Qed.

Theorem cannot_cross_frame e :
  admission e=Install ->
  live e=true /\ delivered e=true /\ otherFrame e=false /\
  (cell e=true -> single e=true) /\
  (single e=true -> onRow e=false /\ backOnRow e=false).
Proof.
  unfold admission. destruct (live e);[|discriminate].
  destruct (single e).
  - destruct (onRow e), (delivered e), (backOnRow e), (cell e), (otherFrame e);
      cbn;intuition discriminate.
  - destruct (delivered e), (cell e), (otherFrame e);cbn;intuition discriminate.
Qed.
Theorem no_stale_single e old now count :
  single e=true -> install e old now count=Install ->
  detached e=false /\ owner e=true /\ unchanged e=true /\ refocused e=false.
Proof.
  intros S. unfold install,fresh. rewrite S.
  destruct (RepairKernel.replace old now true count);[|discriminate].
  destruct (detached e),(owner e),(unchanged e),(refocused e);cbn;intuition discriminate.
Qed.

(* A cell is classified in its one-column inline host on every visit.
   A pipe, heading marker, fence or list prefix in standalone prose
   can have either verdict; neither is an input to the cell decision. *)
Definition fieldEvent e top paired u :=
  revisit e top paired 1 2 1 true (snd (solo u)) 1.
Theorem cell_decision u top paired :
  fieldEvent (deliveredEvent true true) top paired u=
    if snd (solo u) then Stay else Install.
Proof. unfold fieldEvent. destruct (snd (solo u));reflexivity. Qed.
Definition showsRepair (prior next:bool) decision :=
  match decision with Install=>next | _=>prior end.
Theorem cell_stabilizes prefix u rest top paired :
  grid u=true ->
  let again:=snd (solo u) in
  let stable:=showsRepair true again (fieldEvent (deliveredEvent true true) top paired u) in
  parseUnits (prefix++u::rest)=parseUnits prefix++
       (u,stable)::sweep (S (advance 0 prefix)) 0 false [] rest.
Proof.
  intro G. cbn zeta. rewrite every_field by assumption. rewrite cell_decision.
  unfold solo. destruct (output (damaged u) u);reflexivity.
Qed.
Theorem cells_recovered text issue partial pos top pair :
  let u:=unitOf text false true issue partial pos in
  let verdict:=fieldEvent (deliveredEvent true true) top pair u in
  verdict=if andb (orb issue partial) (negb (Nat.eqb (length text) 0)) then Stay else Install.
Proof.
  cbn zeta. rewrite cell_decision. unfold solo,damaged,output.
  destruct issue,partial;reflexivity.
Qed.
Theorem single_recovered broken :
  let verdict:=revisit (deliveredEvent false true) broken false 0 0 0 false broken 1 in
  showsRepair true broken verdict=broken.
Proof. now destruct broken. Qed.
Theorem group_recovered old new blocks :
  revisit (deliveredEvent false false) old false 0 0 0 false new blocks=Install.
Proof. reflexivity. Qed.
Theorem peer_recovered new count :
  revisit (deliveredEvent false true) true true 0 0 0 false new count=Install.
Proof. reflexivity. Qed.
Theorem exact_order multi code :
  effects true code multi=
  Parse::Flush::Fold::Replace::Index::Gutter::
  ((if orb multi code then Font::Background::Highlight::[] else [])++
   Layout::Invalidate::Bind::Context::[]).
Proof. now destruct multi,code. Qed.

(* The presentation splice does not include the terminating separator
   after the last row. No LF, cell marker or repeated suffix is borrowed. *)
Theorem exact_window prefix middle final suffix replacement :
  let original:=prefix++middle++final++suffix in
  let pos:=length prefix in
  let tail:=pos+length middle in
  let out:=mirror original pos tail (S (length final)) replacement in
  out=prefix++replacement++suffix /\
  splice out pos (length replacement) (middle++final)=original.
Proof.
  cbn zeta. unfold mirror,bodySlice. cbn beta iota zeta.
  rewrite <-plus_n_Sm.
  replace (S (length prefix + length middle + length final)-1)
    with (length prefix + length middle + length final)
    by (generalize (length prefix+length middle+length final);intros [|n];reflexivity).
  rewrite <-assoc,sub_plus,<-length_app,(app_assoc middle final suffix),write_exact.
  now rewrite write_exact.
Qed.

(* A single field related to the actual source command and projection.
   The old and new offsets come from independent parses. The E verdict
   is computed at the resulting field and is isolated from every other
   unit, independently of what the standalone parser thought. *)
Theorem edit_leave_reopen p earlier left old right tail i n value whole rich trailing
                    initialFields rest issue partial edge top pair :
  let next:=splice old i n value in
  let u:=unitOf next false true issue partial edge in
  let role:=showsRepair true (snd (solo u))
                 (fieldEvent (deliveredEvent true true) top pair u) in
  let src:=rowWire p++rowWire earlier++rowString (left++old::right)++tail in
  exists a z,
    locate left old right whole rich trailing=Some a /\
    locate left next right whole rich trailing=Some z /\
    tableWrite src (skipRows 0 p) (length (rowWire earlier)+first a)
         (stop a-first a) (encode next)=
      rowWire p++rowWire earlier++rowString (left++next::right)++tail /\
    reopenField (encode next)=next /\
    parseUnits (initialFields++u::rest)=parseUnits initialFields++
      (u,role)::sweep (S (advance 0 initialFields)) 0 false [] rest.
Proof.
  intros next u role src.
  destruct (parsed_edit p earlier left old right tail i n value
                  whole rich whole rich trailing) as [a [z [A [B [W [_ E]]]]]].
  exists a,z. split;[exact A|]. split;[exact B|]. split;[exact W|]. split;[exact E|].
  exact (@cell_stabilizes initialFields u rest top pair eq_refl).
Qed.
Print Assumptions hold_until_leave.
Print Assumptions no_stale_single.
Print Assumptions exact_window.
Print Assumptions edit_leave_reopen.
