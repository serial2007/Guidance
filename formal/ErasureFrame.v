(* A visible interval and its source spelling need not have the same
   length. Project the whole-document erasure into the common command
   machine, including the selection, both history directions and the
   next arbitrary text. The native renderer/marker interface is checked
   separately in Erasure. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Operations Rendering Schedule StringEditor Native NativeEdit
  Selection Restriction Rank Balance DirectUpdate Damage Functions NativeEntries
  GrantProgram Grants Middle UnifiedEdit TypingProgram ErasureProgram Erasure.
Require StructuralProgram.
Set Implicit Arguments.

Definition eraseRequest d (reverse:bool) :=
  Write (choose reverse 0 (size (source d))) EmptyString.
Definition erased d := replace d EmptyString 0.
Definition inserted d (value:string) := replace (erased d) value (size value).
Lemma nil_right (s:Text) : s++[]=s.
Proof. induction s;cbn;congruence. Qed.

(* Writer certificate for a whole old source interval. Includes UTF-16
   text with a dangling surrogate or CR at either end. *)
Theorem whole_grant_clear old :
  proposeOne old [] 0 (length old)=Some [].
Proof.
  pose proof (@single_positive [] old [] []) as H.
  cbn [app length Nat.add] in H. rewrite nil_right in H.
  apply H;[apply start_ok|apply end_ok].
Qed.
Theorem erased_all limit d reverse :
  size (source d)<=limit ->
  send limit d (eraseRequest d reverse)=erased d.
Proof.
  intro H. unfold eraseRequest,erased.
  pose proof (@legal_edit_commits d [] (units (source d)) [] EmptyString reverse limit) as L.
  cbn [length app Nat.add units words map asString ofWords] in L.
  rewrite nil_right,<-plus_n_O in L.
  apply L;try reflexivity.
  - unfold endpoints. rewrite start_ok. cbn [Nat.add andb]. apply end_ok.
  - now apply le_bool.
Qed.
Theorem fresh_input limit d value :
  size value<=limit ->
  send limit (erased d) (CommitText value)=inserted d value.
Proof.
  intro H. unfold inserted.
  pose proof (@every_insert (erased d) [] [] value false limit eq_refl eq_refl eq_refl) as E.
  cbn [length app Nat.add] in E. rewrite nil_right,exact_string in E.
  apply E; now apply le_bool.
Qed.
Theorem exact_endpoints limit d reverse value :
  size (source d)<=limit -> size value<=limit ->
  let next:=invoke limit d (eraseRequest d reverse) in
  let undo:=invoke limit next StepBack in
  let redo:=invoke limit undo StepForward in
  let typed:=invoke limit next (CommitText value) in
  source next=EmptyString /\ currentEnd undo=currentEnd d /\ redo=next /\
  source typed=value /\ bytes (source typed)=bytes value /\
  currentEnd (invoke limit typed StepBack)=currentEnd next /\
  currentEnd (invoke limit (invoke limit typed StepBack) StepBack)=currentEnd d.
Proof.
  intros A B. rewrite implemented_request,erased_all by assumption. cbn zeta.
  rewrite (implemented_request limit (erased d) (CommitText value)).
  rewrite fresh_input by assumption. repeat split.
Qed.
Print Assumptions whole_grant_clear.
Print Assumptions exact_endpoints.

Definition exactFrame broken cfg limit m command (result:Document) pos local width extra :=
  let start:=F broken cfg (logic m) in
  let expected:=F broken cfg result in
  let next:=applyRequest broken cfg limit m command in
  logic next=result /\ invariant broken cfg next /\
  applyOne start (R broken cfg limit m command local width extra) pos
                  (reference start pos)=reference expected pos /\
  (reference start pos<>reference expected pos ->
   written (request local width start (projection next)) extra pos=true).

Lemma lift_request broken cfg limit m command result pos local width extra :
  invariant broken cfg m -> send limit (logic m) command=result ->
  exactFrame broken cfg limit m command result pos local width extra.
Proof. intros I <-. exact (@request_frame broken cfg limit m command pos local width extra I). Qed.

Theorem clear_frames broken cfg limit m reverse value pos local width extra :
  invariant broken cfg m ->
  size (source (logic m))<=limit -> size value<=limit ->
  let d:=logic m in let erase:=eraseRequest d reverse in
  let blank:=applyRequest broken cfg limit m erase in
  let undo:=applyRequest broken cfg limit blank StepBack in
  let redo:=applyRequest broken cfg limit undo StepForward in
  let restored:=document (currentEnd d) (undoStack d)
                    (currentEnd (erased d)::[]) (clip d) None in
  exactFrame broken cfg limit m erase (erased d) pos local width extra /\
  exactFrame broken cfg limit blank StepBack restored pos local width extra /\
  exactFrame broken cfg limit undo StepForward (erased d) pos local width extra /\
  exactFrame broken cfg limit redo (CommitText value) (inserted d value) pos local width extra.
Proof.
  intros I A B d erase blank undo redo restored.
  pose proof (@lift_request broken cfg limit m erase (erased d) pos local width extra
      I (@erased_all limit d reverse A)) as First.
  split;[exact First|].
  destruct First as [X [J _]]. change (logic blank=erased d) in X.
  assert (U:send limit (logic blank) StepBack=restored) by (rewrite X;reflexivity).
  pose proof (@lift_request broken cfg limit blank StepBack restored pos local width extra J U) as Second.
  split;[exact Second|].
  destruct Second as [Y [K _]]. change (logic undo=restored) in Y.
  assert (D:send limit (logic undo) StepForward=erased d) by (rewrite Y;reflexivity).
  pose proof (@lift_request broken cfg limit undo StepForward (erased d) pos local width extra K D) as Third.
  split;[exact Third|].
  destruct Third as [Z [M _]]. change (logic redo=erased d) in Z.
  apply lift_request;[exact M|]. rewrite Z. now apply fresh_input.
Qed.
Print Assumptions clear_frames.

Require Import Metadata BoundarySearch Bridge.
(* Each item contributes S x logical units. The input may be split at
   any set of positions, into leaves or into child pages. The independent
   rank counts complete preceding pieces one by one. *)
Fixpoint preceding xs p :=
  match xs with
  | []=>0
  | x::tail=>if Nat.leb p x then 0 else S (preceding tail (p-S x))
  end.
Lemma rank_limit xs : forall pos, preceding xs pos<=length xs.
Proof.
  induction xs;intro p;[constructor|].
  cbn [preceding length]. destruct (Nat.leb p a);[apply le_0_n|now apply le_n_S].
Qed.
Lemma leb_plus n x y : Nat.leb (n+x) (n+y)=Nat.leb x y.
Proof. induction n;cbn;auto. Qed.
Lemma prior_positive a b : Nat.leb a b=false -> S b<=a.
Proof. revert b. induction a; intros [|b] H;try discriminate;now apply le_n_S;auto using le_0_n. Qed.
Lemma page_end xs : forall pos i, i<length xs ->
  pastAt (extent (firstn (S i) xs)) pos=Nat.ltb i (preceding xs pos).
Proof.
  induction xs as [|x xs IH]; intros pos i L;[inversion L|].
  cbn [firstn extent preceding]. unfold pastAt.
  destruct (Nat.leb pos x) eqn:P.
  - apply le_bool in P. assert (H:Nat.leb (S x+extent (firstn i xs)) pos=false).
    { destruct (Nat.leb _ _) eqn:E;try reflexivity. apply le_bool in E.
      exfalso. exact (no_cycle (trans (plus_left _ _) (trans E P))). }
    exact H.
  - apply prior_positive in P.
    pose proof (split_order _ _ (proj1 (le_bool _ _) P)) as K.
    rewrite <- K,leb_plus,sub_plus.
    destruct i as [|i].
    + apply le_bool,le_0_n.
    + apply IH. now apply le_S_n.
Qed.
Theorem lower_exact xs pos : lowerPage xs pos=Some (preceding xs pos).
Proof.
  apply partition_cut.
  - split;[apply le_0_n|]. split;[apply rank_limit|].
    now intros i _ L;apply page_end.
  - replace (length xs-0) with (length xs) by (now destruct (length xs)). constructor.
Qed.
Lemma last_rank xs : preceding xs (extent xs)=length xs.
Proof.
  induction xs as [|x xs IH];[reflexivity|].
  cbn [extent preceding length].
  change ((if Nat.ltb (x+extent xs) x then 0 else S (preceding xs (S x+extent xs-S x)))=S (length xs)).
  rewrite (less_false _ _ (proj1 (le_bool _ _) (plus_left x (extent xs)))).
  rewrite sub_plus,IH. reflexivity.
Qed.
Theorem no_survivors branch xs : clearRoot branch xs=Some [].
Proof.
  destruct xs as [|x xs];[reflexivity|].
  unfold clearRoot. destruct branch.
  - unfold outerClip. rewrite (proj1 (le_bool _ _) (le_n (extent (x::xs)))). reflexivity.
  - unfold clearLeaf. rewrite !lower_exact,last_rank,!self_equal. reflexivity.
Qed.
(* Erasure produces an empty proposal, even if both exports were
   empty. Authority still depends separately on replay and the grant. *)
Definition clearOffer old prev visible text absent attempts check :=
 StructuralProgram.baselineOffer old prev visible text [] absent attempts check.
Theorem erase_hidden_syntax branch xs prev s visible text absent attempts check :
  let result:=clearOffer s prev visible text absent attempts check in
  clearRoot branch xs=Some [] /\
  fst result=[] /\ snd result=check [] /\
  proposeOne s (fst result) 0 (length s)=Some [].
Proof. intro result. split;[apply no_survivors|]. split;[reflexivity|]. split;[reflexivity|apply whole_grant_clear]. Qed.
Print Assumptions lower_exact.
Print Assumptions no_survivors.
Print Assumptions erase_hidden_syntax.

(* A visible row count is not a source length. Pick the endpoints from
   the entire visible root. Only releaseCall selects the reset branch.
   Project the resulting empty spelling against the old source, including
   any hidden delimiters, via the exact single-grant writer. *)
Definition fullCall (w:Object C_WritingPage_cb0a2166e753) doc stamp n (reverse deferred:bool)
  : Args F_WritingPage_eraseText :=
  let x:=if reverse then n else 0 in let y:=if reverse then 0 else n in
  (w,(cursor doc stamp (Offset x) (Offset y) false,(deferred,tt))).
Lemma full_call_ready w doc stamp n reverse deferred l z literal :
  releaseCall n l z literal false false true (fullCall w doc stamp n reverse deferred)=true <->
  0<n.
Proof.
  unfold releaseCall,fullCall. cbn [cursorAnchor cursorPoint cursorComplex].
  destruct (StringEditor.edges 0 n reverse eq_refl) as [X Y].
  rewrite X,Y. destruct n as [|n].
  - split;[discriminate|intro H;inversion H].
  - split;[auto using le_n_S,le_0_n|].
    intro L. change (clearsOwner 0 (S n) (S n) l z literal false=true).
    apply owner_exact. auto 10 using le_n.
Qed.

Theorem erase_from_invocation w doc stamp reverse deferred a widths branch l z literal
    previousExport prior current absent attempts check normal stored verbatim rule blockFace currentFace
    broken cfg limit d payload pos local width extra :
  let pieces:=a::widths in let visible:=extent pieces in
  let args:=fullCall w doc stamp visible reverse deferred in
  let freed:=releaseCall visible l z literal false false true args in
  let raw:=units (source d) in
  let cleared:=fst (clearOffer raw previousExport prior current absent attempts check) in
  let edit:=eraseRequest d reverse in let m:=initial broken cfg d in
  let blank:=applyRequest broken cfg limit m edit in
  size (source d)<=limit -> size payload<=limit ->
  freed=true /\ clearRoot branch pieces=Some [] /\
  proposeOne raw cleared 0 (length raw)=Some [] /\
  finish freed (length cleared) normal stored verbatim rule false true false blockFace currentFace=
    after false (Prose (preferred normal stored)) (Prose (preferred normal stored)) /\
  exactFrame broken cfg limit m edit (erased d) pos local width extra /\
  exactFrame broken cfg limit blank (CommitText payload) (inserted d payload) pos local width extra /\
  source (logic (applyRequest broken cfg limit blank (CommitText payload)))=payload.
Proof.
  intros pieces visible args freed raw cleared edit m blank A B.
  assert (F:freed=true).
  { apply full_call_ready. unfold visible,pieces. cbn [extent]. apply le_n_S,le_0_n. }
  split;[exact F|]. split;[apply no_survivors|]. split;[apply whole_grant_clear|].
  split;[rewrite F;apply both_slots|].
  assert (C:exactFrame broken cfg limit m edit (erased d) pos local width extra).
  { apply lift_request;[apply initialized|apply erased_all;assumption]. }
  split;[exact C|]. destruct C as [E [I _]].
  change (logic blank=erased d) in E.
  assert (N:exactFrame broken cfg limit blank (CommitText payload)
                       (inserted d payload) pos local width extra).
  { apply lift_request;[exact I|]. rewrite E. now apply fresh_input. }
  split;[exact N|]. rewrite (proj1 N). reflexivity.
Qed.
Print Assumptions full_call_ready.
Print Assumptions erase_from_invocation.
