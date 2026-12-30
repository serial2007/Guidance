(* The last native paragraph is a sentinel, never a surviving owner.
   Character formatting and paragraph type must both be chosen before
   ending the edit. A real empty fence still owns its delimiters. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Operations Rendering StringEditor NativeEdit Selection
  Restriction Rank Balance Damage TypingProgram.
Set Implicit Arguments.
Lemma either a b : orb a b=true <-> (a=true \/ b=true).
Proof. destruct a,b;cbn;intuition discriminate. Qed.
Theorem owner_exact first stop count left right repair rectangular :
  clearsOwner first stop count left right repair rectangular=true <->
  rectangular=false /\ first<stop /\ stop<=count /\
   ((first=0 /\ stop=count) \/ (repair=true /\ first=left /\ stop=right)).
Proof.
  unfold clearsOwner. split.
  - intro H. apply andb_iff in H as [H A]. apply andb_iff in H as [H L].
    apply andb_iff in H as [H K]. destruct rectangular;[discriminate|].
    split;[reflexivity|]. split;[now apply le_bool|]. split;[now apply le_bool|].
    apply either in A as [A|A];apply andb_iff in A as [P Q];apply eqb_true in Q.
    + apply eqb_true in P. auto.
    + apply andb_iff in P as [T B]. apply eqb_true in B. auto.
  - intros [-> [S [N C]]]. apply andb_iff. split.
    + apply andb_iff. split;[apply andb_iff;split;[reflexivity|now apply le_bool]|now apply le_bool].
    + apply either. destruct C as [[-> ->]|[-> [-> ->]]];[left|right];now rewrite !self_equal.
Qed.
Theorem whole_both_directions (s:Text) reverse left right repair :
  let a:=if reverse:bool then length s else 0 in
  let b:=if reverse then 0 else length s in
  clearsOwner (lowerEdge a b) (upperEdge a b) (length s) left right repair false=true <->
    s<>[].
Proof.
  intros a b.
  destruct (StringEditor.edges 0 (length s) reverse eq_refl) as [F Z].
  unfold a,b. rewrite F,Z. destruct s as [|x xs];[split;[discriminate|congruence]|]. split;[congruence|]. intro H. apply owner_exact. cbn;auto 8 using le_n_S, le_0_n.
Qed.
Theorem replace_after_clear (s incoming:Text) :
  let empty:=splice s 0 (length s) [] in
  empty=[] /\ splice empty 0 0 incoming=incoming.
Proof.
  intro cleared. assert (E:cleared=[]).
  { unfold cleared,splice. cbn [firstn app Nat.add].
    induction s;[reflexivity|exact IHs]. }
  rewrite E. split;[reflexivity|]. cbn [splice firstn app skipn].
  change (incoming++[]=incoming). induction incoming;cbn;[reflexivity|now f_equal].
Qed.
Print Assumptions owner_exact.
Print Assumptions whole_both_directions.
Print Assumptions replace_after_clear.

Require Import ErasureProgram NativeEntries UnifiedEdit DirectUpdate.
(* These are independently observable slots in the widget. A clear
   operation may not derive one from the other after the last join. *)
Inductive Face := Field | Prose (properties:Text).
Record State := after { protectedBlock:bool; markerFace:Face; inputFace:Face }.
Definition present (f:option Text) :=
  match f with Some _=>true | None=>false end.
Definition preferred (normal stored:option Text) : Text :=
  match normal,stored with
  | Some f,_=>f | None,Some f=>f | None,None=>[]
  end.
Definition resolve release normal stored :=
  if recover release (present normal) then Some (preferred normal stored) else normal.
Definition finish release remaining (normal stored:option Text) verbatim rule
                  table plainMarker stillSelected oldMarker oldInput :=
  let wanted:=resolve release normal stored in
  let reset:=resetMarker release remaining in
  let commit:=fun prior=>match wanted with Some f=>Prose f | None=>prior end in
  after
   (if andb reset (restoreBlock verbatim rule) then false else orb verbatim rule)
   (if andb reset (allowMarker table plainMarker) then commit oldMarker else oldMarker)
   (if setInput (present wanted) stillSelected then commit oldInput else oldInput).

Theorem both_slots normal stored verbatim rule plainMarker oldMarker oldInput :
  finish true 0 normal stored verbatim rule false plainMarker false oldMarker oldInput=
  after false (Prose (preferred normal stored)) (Prose (preferred normal stored)).
Proof. destruct normal,stored,verbatim,rule;reflexivity. Qed.
Theorem keep_table_marker released remaining n s code rule selected marker input :
  markerFace (finish released remaining n s code rule true false selected marker input)=marker.
Proof. unfold finish. cbn [markerFace]. now destruct (resetMarker _ _). Qed.
Theorem keep_partial remaining n s code rule table plain selected marker input :
  markerFace (finish false remaining n s code rule table plain selected marker input)=marker /\
  protectedBlock (finish false remaining n s code rule table plain selected marker input)=orb code rule.
Proof. split;reflexivity. Qed.

(* Neither attachment nor the order of the selection is presumed.
   Only a nonempty interval matching the complete document or the
   exact repair row releases the old owner. *)
Definition releaseCall n left right repair locked gone attached
   (a:Args F_WritingPage_eraseText) :=
  let '(_, (c,_)):=a in
  match cursorAnchor c,cursorPoint c with
  | Offset x,Offset y=>
    let first:=lowerEdge x y in let stop:=upperEdge x y in
    if eraseReady locked gone attached (Nat.ltb first stop)
    then clearsOwner first stop n left right repair (cursorComplex c)
    else false
  | _,_=>false
  end.
Theorem ready_exact locked gone attached selected :
  eraseReady locked gone attached selected=true <->
  locked=false /\ gone=false /\ attached=true /\ selected=true.
Proof. destruct locked,gone,attached,selected;cbn;intuition discriminate. Qed.
Theorem release_from_call n left right repair locked gone attached
  (a:Args F_WritingPage_eraseText) :
  let '(_, (c,_)):=a in
  releaseCall n left right repair locked gone attached a=true <->
  exists x y, cursorAnchor c=Offset x /\ cursorPoint c=Offset y /\
    locked=false /\ gone=false /\ attached=true /\ cursorComplex c=false /\
    lowerEdge x y<upperEdge x y /\ upperEdge x y<=n /\
    ((lowerEdge x y=0 /\ upperEdge x y=n) \/
     (repair=true /\ lowerEdge x y=left /\ upperEdge x y=right)).
Proof.
  destruct a as [w [c []]]. unfold releaseCall. split.
  - destruct (cursorAnchor c) as [|x], (cursorPoint c) as [|y];try discriminate.
    destruct (eraseReady _ _ _ _) eqn:G;[|discriminate].
    apply ready_exact in G as [L [N [A _]]]. intro H. apply owner_exact in H.
    exists x,y. tauto.
  - intros [x [y [-> [-> [-> [-> [-> [C [V [W B]]]]]]]]]].
    unfold Nat.ltb. rewrite (proj1 (le_bool _ _) V). cbn [eraseReady negb orb].
    apply owner_exact. tauto.
Qed.

Theorem clear_then_type (s:Text) replacement reverse left right repair normal stored
          verbatim rule marker input :
  let x:=if reverse:bool then length s else 0 in
  let y:=if reverse then 0 else length s in
  let release:=clearsOwner (lowerEdge x y) (upperEdge x y)
                           (length s) left right repair false in
  let result:=splice s 0 (length s) [] in
  s<>[] ->
  finish release (length result) normal stored verbatim rule false true false marker input=
   after false (Prose (preferred normal stored)) (Prose (preferred normal stored)) /\
  result=[] /\ splice result 0 0 replacement=replacement.
Proof.
  intros x y release result H.
  pose proof (proj2 (whole_both_directions s reverse left right repair) H) as G.
  change (release=true) in G. pose proof (replace_after_clear s replacement) as P.
  split;[rewrite G;unfold result;rewrite (proj1 P);apply both_slots|exact P].
Qed.
Print Assumptions both_slots.
Print Assumptions keep_table_marker.
Print Assumptions keep_partial.
Print Assumptions release_from_call.
Print Assumptions clear_then_type.
