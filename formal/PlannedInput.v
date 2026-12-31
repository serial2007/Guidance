(* A native damage notification may report more than the changed text.
   The issued input defines both the source value and the history boundary.
   Replay the edit first and derive the receipt independently. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Operations Rendering Schedule StringEditor
  Native NativeEdit Selection Restriction Rank Balance DirectUpdate Damage
  Functions UnifiedEdit Notice FormulaDraft Commands RankSplice.
Set Implicit Arguments.

Require Import PlanProgram.

Theorem ack_exact limit n m r p k j :
  acknowledge limit n m r p k j=true <->
  exists take put stop,
    nativeExtent (Some n) (Some m) (Some p) (Some k) (Some j)=Some(take,put) /\
    nativeRestrict limit (Some (position r)) (Some (position r+removed r))
      (Some p) (Some take) (Some put) =
       Some(position r,removed r,added r,stop).
Proof.
  unfold acknowledge. split.
  - destruct (nativeExtent _ _ _ _ _) as [[take put]|];[|discriminate].
    destruct (nativeRestrict _ _ _ _ _ _) as [[[[a b] c] d]|] eqn:R;[|discriminate].
    intro E. apply andb_iff in E as [AB C]. apply andb_iff in AB as [A B].
    apply eqb_true in A,B,C. subst. exists take,put,d. auto.
  - intros [take [put [end_ [E R]]]]. rewrite E,R,!self_equal. reflexivity.
Qed.

Theorem wide_ack limit p l n k r oldTail newTail :
  let a:=p+l in let before:=l+n+r in let after:=l+k+r in
  p+before<=limit -> p+after<=limit ->
  acknowledge limit (p+before) (p+after) (receipt a n k)
    p (notified before oldTail) (notified after newTail)=true.
Proof.
  intros a before after L M. apply ack_exact.
  exists before,after,(a+k). split.
  - pose proof (native_extent_exact p before after 0 oldTail newTail
                  (fun _=>eq_refl) (fun _=>eq_refl)) as E.
    now rewrite <- !plus_n_O in E.
  - apply native_selection;apply le_bool; unfold a,before,after in *;
      now rewrite <- !assoc in *.
Qed.

Theorem prepare_inside limit s a b v r out :
  prepare limit s a b v=Some(r,out) ->
  let x:=position r in let n:=removed r in
  x+n<=length s /\ length out<=limit /\
  out=firstn x s++v++skipn (x+n) s.
Proof.
  unfold prepare. destruct (spliceable _ _ _ _ _) eqn:F;[|discriminate].
  intro Q. injection Q as A B. subst. cbn [position removed].
  apply capacity in F. destruct F as [_ [L [U W]]].
  assert (H:lowerEdge a b+(upperEdge a b-lowerEdge a b)<=length s).
  { apply le_bool,add_within;now apply le_bool. }
  split;[exact H|]. split;[|reflexivity].
  now rewrite FormulaDraft.result_length by exact H.
Qed.
Print Assumptions prepare_inside.
Print Assumptions ack_exact.
Print Assumptions wide_ack.

Require Import InputMethod NativeEntries.
Definition signedPlan limit (args:Args F_SourceEdit_PlannedInput_prepare) :=
  match args with
  | (Offset n,(Offset a,(Offset b,(Offset k,_))))=>
      let l:=lowerEdge a b in let u:=upperEdge a b in
      if spliceable n l (u-l) k limit then Some (receipt l (u-l) k) else None
  | _=>None
  end.
Definition validArguments limit (args:Args F_SourceEdit_PlannedInput_prepare) r :=
  exists n a b k, args=(Offset n,(Offset a,(Offset b,(Offset k,tt)))) /\
    upperEdge a b<=n /\ n<=limit /\ n-(upperEdge a b-lowerEdge a b)+k<=limit /\
    r=receipt (lowerEdge a b) (upperEdge a b-lowerEdge a b) k.

Lemma exact_capacity limit n a b k :
  spliceable n (lowerEdge a b) (upperEdge a b-lowerEdge a b) k limit=true <->
    upperEdge a b<=n /\ n<=limit /\ n-(upperEdge a b-lowerEdge a b)+k<=limit.
Proof.
  destruct (InputMethod.ordered a b) as [X [_ [Y _]]].
  pose proof (trans X Y) as O. split.
  - intro H. apply capacity in H as [M [L [U T]]].
    split;[|auto]. apply le_bool.
    pose proof (add_within _ _ _ (proj1 (le_bool _ _) L) (proj1 (le_bool _ _) U)) as H.
    now rewrite (split_order _ _ (proj1 (le_bool _ _) O)) in H.
  - intros [U [M T]]. apply capacity.
    split;[exact M|]. split;[exact (trans O U)|].
    split;[apply le_bool,sub_le;now apply le_bool|exact T].
Qed.
Theorem prepare_from_call limit args r :
  signedPlan limit args=Some r <-> validArguments limit args r.
Proof.
  split.
  - destruct args as [[|n] [[|a] [[|b] [[|k] []]]]];try discriminate.
    cbn [signedPlan]. destruct (spliceable _ _ _ _ _) eqn:H;[|discriminate].
    apply exact_capacity in H. intros [= <-]. exists n,a,b,k. tauto.
  - intros [n [a [b [k [-> [U [M [T ->]]]]]]]].
    cbn [signedPlan]. rewrite (proj2 (exact_capacity _ _ _ _ _) (conj U (conj M T))). reflexivity.
Qed.

Theorem prepared_undo_and_frame broken cfg limit m l old r payload reverse pixel local width extra :
  let d:=logic m in let a:=length l in let z:=a+length old in
  let x:=if reverse:bool then z else a in let y:=if reverse then a else z in
  let args:Args F_SourceEdit_PlannedInput_prepare :=
      (Offset (size (source d)),(Offset x,(Offset y,(Offset (size payload),tt)))) in
  let request_:=Write (choose reverse a z) payload in
  let next:=applyRequest broken cfg limit m request_ in
  invariant broken cfg m ->
  units (source d)=l++old++r ->
  endpoints (source d) a (length old)=true ->
  length l+length old+length r<=limit ->
  length l+length r+size payload<=limit ->
  let original:=F broken cfg d in
  let expected:=replace d (asString (l++units payload++r)) (a+size payload) in
  signedPlan limit args=Some (receipt a (length old) (size payload)) /\
  prepare limit (units (source d)) x y (units payload)=
      Some (receipt a (length old) (size payload),l++units payload++r) /\
  logic next=expected /\ undoStack (logic next)=currentEnd d::undoStack d /\
  applyOne original (R broken cfg limit m request_ local width extra) pixel (reference original pixel)
    =reference (F broken cfg expected) pixel /\
  (reference original pixel<>reference (F broken cfg expected) pixel ->
   written (request local width original (projection next)) extra pixel=true).
Proof.
  intros d a z x y args e next I S B A V before expected.
  pose proof (proj1 (le_bool _ _) A) as L. pose proof (proj1 (le_bool _ _) V) as U.
  pose proof (@size_legal _ _ _ _ _ L U) as ready.
  destruct (StringEditor.edges a z reverse (le_plus a (length old))) as [G J].
  change (lowerEdge x y=a) in G. change (upperEdge x y=z) in J.
  assert (Q:spliceable (size (source d)) (lowerEdge x y)
    (upperEdge x y-lowerEdge x y) (size payload) limit=true).
  { unfold size at 1. rewrite G,J,S,!length_app,assoc. unfold z. now rewrite sub_plus. }
  split;[unfold args;cbn [signedPlan];rewrite Q,G,J;unfold z;now rewrite sub_plus|].
  split.
  - unfold prepare. unfold size in Q. rewrite Q,G,J,S. unfold z.
    now rewrite sub_plus,write_exact.
  - pose proof (@legal_edit_commits d l old r payload reverse limit S B L U) as H.
    change (send limit (logic m) e=expected) in H.
    pose proof (@request_frame broken cfg limit m e pixel local width extra I) as [R [_ [P W]]].
    rewrite H in R,P,W. split;[exact R|]. split;[unfold next;rewrite R;reflexivity|].
    exact (conj P W).
Qed.
Print Assumptions prepare_from_call.
Print Assumptions prepared_undo_and_frame.

(* A receiver is an explicit parameter in the generated ABI. The only
   states a PlannedInput can be constructed from have passed prepare.
   A stale or foreign receiver cannot acknowledge a later delivery. *)
Definition ackCall limit (open:option (nat*Receipt))
  (callArgs:Args F_SourceEdit_PlannedInput_acknowledges) :=
  match open,callArgs with
  | Some (n,r),(_, (Offset m,(Offset p,(Offset k,(Offset j,_))))) =>
    acknowledge limit n m r p k j
  | _,_=>false
  end.
Theorem ack_from_call limit open args :
  ackCall limit open args=true <->
  exists address n r m p k j take put stop,
    open=Some (n,r) /\ args=(address,(Offset m,(Offset p,(Offset k,(Offset j,tt))))) /\
    nativeExtent (Some n) (Some m) (Some p) (Some k) (Some j)=Some(take,put) /\
    nativeRestrict limit (Some (position r)) (Some (position r+removed r))
      (Some p) (Some take) (Some put) =
       Some(position r,removed r,added r,stop).
Proof.
  split.
  - destruct open as [[n r]|];[|discriminate].
    destruct args as [object_ [[|m] [[|p] [[|k] [[|j] []]]]]];try discriminate.
    cbn [ackCall]. intro A. apply ack_exact in A as [take [put [stop [E R]]]].
    exists object_,n,r,m,p,k,j,take,put,stop. auto.
  - intros [addr [n [r [m [p [k [j [take [put [stop [-> [-> [E R]]]]]]]]]]]]].
    cbn [ackCall]. apply ack_exact. exists take,put,stop. auto.
Qed.

(* This is the candidate and the geometry gate only. A mismatch
   retires the offer even if a later notification would fit. The live
   tree is assigned only by DeliveryProgram.acceptDraft after comparison
   with actual capture. *)
Inductive Phase :=
  | Missed (old next:Text)
  | OnRoot (old:Text)
  | OnProjection (old next:Text) (expected:Receipt)
  | Received (old next:Text) (accepted:Receipt).
Definition candidateText phase :=
  match phase with OnRoot s=>s | Missed _ s | OnProjection _ s _|Received _ s _=>s end.
Definition deliver limit phase args :=
  match phase with
  | OnProjection old next expected=>
    if ackCall limit (Some (length old,expected)) args
    then Received old next expected else Missed old next
  | _=>phase
  end.
Fixpoint drain limit s (events:list (Args F_SourceEdit_PlannedInput_acknowledges)) :=
  match events with []=>s | e::es=>drain limit (deliver limit s e) es end.

Theorem projection_never_authors limit phase events :
  candidateText (drain limit phase events)=candidateText phase.
Proof.
  revert phase. induction events as [|e es IH];intro phase;[reflexivity|].
  cbn [drain]. rewrite IH. destruct phase;cbn [deliver];try reflexivity.
  now destruct (ackCall _ _ _).
Qed.
Theorem consumed_once limit old next r events :
  drain limit (Received old next r) events=Received old next r.
Proof. induction events;[reflexivity|exact IHevents]. Qed.

Theorem mismatch_spent limit old next events :
  drain limit (Missed old next) events=Missed old next.
Proof. induction events;[reflexivity|exact IHevents]. Qed.

Theorem one_owned_step limit left old right v stale :
  let loc:=length left in
  let len:=length old in
  let s:=left++old++right in let next:=left++v++right in
  let command:=receipt loc len (length v) in
  length s<=limit -> length next<=limit ->
  prepare limit s loc (loc+len) v=Some(command,next) /\
  candidateText (drain limit (OnProjection s next command) stale)=
    left++v++right /\
  splice next loc (length v) old=s /\
  (forall args, deliver limit (OnProjection s next command) args =
    if ackCall limit (Some (length s,command)) args
    then Received s next command else Missed s next).
Proof.
  intros loc len s next command A C.
  unfold s in A. unfold next in C. rewrite !length_app,assoc in A.
  rewrite !length_app,(comm (length v)),assoc in C.
  pose proof (StringEditor.edges loc (loc+len) false (le_plus loc len)) as [L R].
  split.
  - unfold prepare. cbn in L,R. rewrite L,R,sub_plus.
    unfold s,next,loc,len. rewrite !length_app,assoc.
    rewrite (size_legal _ _ _ _ _ (proj1 (le_bool _ _) A) (proj1 (le_bool _ _) C)).
    now rewrite write_exact.
  - split;[apply projection_never_authors|].
  split;[apply write_exact|reflexivity].
Qed.
Print Assumptions ack_from_call.
Print Assumptions projection_never_authors.
Print Assumptions consumed_once.
Print Assumptions one_owned_step.

(* PieceText::boundary reads offset+(position-start); the Clang gate
   in source_call.py checks this order. Two absolute positions may both
   be large. No intermediate result needs their sum. *)
Theorem backing_coordinate limit (prefix skipped piece suffix:Text) index :
  length (prefix++piece)<=limit ->
  length (skipped++piece++suffix)<=limit ->
  index<length piece ->
  let position:=length prefix+index in
  let relative:=position-length prefix in
  let address:=length skipped+relative in
  position<limit /\ relative=index /\ address<limit /\
  skipn address (skipped++piece++suffix)=skipn index (piece++suffix).
Proof.
  intros V B I pos relative address. unfold address,relative,pos.
  rewrite length_app in V.
  rewrite !length_app in B. rewrite sub_plus.
  assert (P:forall a b c, b<c -> a+b<a+c).
  { intros a b c H. unfold lt in *. rewrite plus_n_Sm.
    rewrite (comm a (S b)),(comm a c). apply le_bool,add_right,le_bool. exact H. }
  split;[exact (trans (P _ _ _ I) V)|]. split;[reflexivity|].
  split.
  - exact (trans (P _ _ _ (trans I (plus_left _ _))) B).
  - clear V B. induction skipped as [|x xs IH];[reflexivity|exact IH].
Qed.
Print Assumptions backing_coordinate.

Require Import Endings.
(* The two liveness observations are distinct. The raw path does not
   consult the body owner. The body path must have an attached literal
   row paired with the same source spelling before it can publish. *)
Lemma or_false a b : orb a b=false <-> a=false /\ b=false.
Proof. destruct a,b;cbn;intuition discriminate. Qed.
Lemma not_false a : negb a=false <-> a=true.
Proof. destruct a;cbn;intuition discriminate. Qed.
Lemma not_true a : negb a=true <-> a=false.
Proof. destruct a;cbn;intuition discriminate. Qed.

Theorem gate_iff raw loading locked gone complex attached basis current link projected
  pending verbatim table within lost valid n m :
  entryGate raw loading locked gone complex attached basis current link projected
    pending verbatim table within lost valid n m=true <->
  loading=false /\ locked=false /\ gone=false /\ complex=false /\ attached=true /\
  (raw=true \/ (basis=true /\ current=true /\ link=false /\ projected=false /\
                pending=false /\ verbatim=true /\ table=false /\ within=true)) /\
  lost=false /\ valid=true /\ n=m.
Proof.
  unfold entryGate. split.
  - intro H. destruct (orb _ _) eqn:E;[discriminate|].
    destruct (andb _ _) eqn:S;[discriminate|].
    apply not_true in H. apply or_false in H as [H N].
    apply not_false in N. apply eqb_true in N.
    apply or_false in H as [L V]. apply not_false in V.
    apply or_false in E as [E A]. apply not_false in A.
    apply or_false in E as [E B]. apply or_false in E as [E C].
    apply or_false in E as [D F]. repeat split;try assumption.
    destruct raw;[left;reflexivity|right]. cbn [negb andb] in S.
    apply or_false in S as [S W]. apply not_false in W.
    apply or_false in S as [S T]. apply or_false in S as [S U]. apply not_false in U.
    apply or_false in S as [S P]. apply or_false in S as [S Q].
    apply or_false in S as [S R]. apply or_false in S as [J K].
    apply not_false in J,K. auto 10.
  - intros [-> [-> [-> [-> [-> [A [-> [-> ->]]]]]]]].
    rewrite self_equal. destruct A as [->|[-> [-> [-> [-> [-> [-> [-> ->]]]]]]]];[reflexivity|now destruct raw].
Qed.

Record Environment := context {
  sourceMode:bool; loadingNow:bool; lockedNow:bool; nullAtEntry:bool; attachedNow:bool;
  hasBasis:bool; sameBasis:bool; linkPage:bool; projectedDraft:bool; pendingSection:bool;
  verbatimRow:bool; inTable:bool; sameRow:bool; nullAfterRead:bool; rowValid:bool;
  covered:nat; displayed:nat
}.
Definition admissible e c :=
  entryGate (sourceMode e) (loadingNow e) (lockedNow e) (nullAtEntry e)
    (cursorComplex c) (attachedNow e) (hasBasis e) (sameBasis e) (linkPage e)
    (projectedDraft e) (pendingSection e) (verbatimRow e) (inTable e) (sameRow e)
    (nullAfterRead e) (rowValid e) (covered e) (displayed e).
Definition payloadUnits text := map (fun u=>if Nat.eqb u (8*1024+41) then LF else u)
                                     (normalized (units (UnifiedEdit.spelling text))).
Definition editorPlan limit e (args:Args F_Editor_authorText) :=
  let '(_, (c,(text,_))):=args in
  if admissible e c then
    let value:=payloadUnits text in
    match signedPlan limit (Offset (covered e),(cursorAnchor c,(cursorPoint c,(Offset (length value),tt)))) with
    | Some r=>if andb (Nat.eqb (removed r) 0) (Nat.eqb (added r) 0)
              then None else Some (r,value)
    | None=>None
    end
  else None.
Theorem plan_from_editor limit e (args:Args F_Editor_authorText) r value :
  let '(_, (c,(text,_))):=args in
  editorPlan limit e args=Some (r,value) <->
  admissible e c=true /\ value=payloadUnits text /\
  validArguments limit (Offset (covered e),(cursorAnchor c,(cursorPoint c,(Offset (length value),tt)))) r /\
  (removed r<>0 \/ added r<>0).
Proof.
  destruct args as [owner [c [text paint]]].
  unfold editorPlan. split.
  - destruct (admissible e c);[|discriminate].
    destruct (signedPlan _ _) as [result|] eqn:E;[|discriminate].
    apply prepare_from_call in E.
    destruct (andb _ _) eqn:H;[discriminate|].
    intro K. injection K as <- <-. repeat split;auto.
    destruct (removed result), (added result);cbn in *;intuition discriminate.
  - intros [-> [-> [A Q]]]. apply prepare_from_call in A. rewrite A.
    destruct (removed r),(added r);cbn;intuition discriminate.
Qed.
Print Assumptions gate_iff.
Print Assumptions plan_from_editor.
