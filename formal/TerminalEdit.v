(* Source sites have a structural order even when offsets compare equal.
   All previously issued writes (including any number of delimiter
   insertions at EOF) precede the new paragraph outside the owner. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Native NativeEdit StringEditor Balance
               Middle FenceProgram FenceLexer.
Set Implicit Arguments.

Require Import CommandProgram.
Lemma nil_tail s : (s:Text)++[]=s.
Proof. induction s;cbn;congruence. Qed.
Lemma source_order p value :
  before (postscript p value)=before p /\ after (postscript p value)=after p++value.
Proof.
  induction p as [r|k x y rest [L R]].
  - cbn [before after postscript app]. now rewrite !nil_tail.
  - cbn [before after postscript]. now rewrite L,R,<- !app_assoc.
Qed.
Theorem terminal_grant p value : forall s offset,
  offset+length (before p)=length s -> legal s offset p ->
  legal s offset (postscript p value).
Proof.
  induction p as [r|k x y rest IH]; intros s offset L H.
  - cbn [before] in L. cbn [legal postscript length].
    now rewrite <-plus_n_O,L,end_ok.
  - cbn [legal postscript] in *. destruct H as [A [B C]].
    split;[assumption|]. split;[assumption|]. apply IH;[|assumption].
    cbn [before] in L. rewrite !length_app in L. now rewrite <- !assoc.
Qed.
Theorem native_postscript p value :
  legal (before p) 0 p ->
  submitAll (before p) 0 (postscript p value) (Some (0,[])) =
    Some (after p ++ value).
Proof.
  intro G. destruct (source_order p value) as [A B].
  pose proof (native_all_edits (postscript p value)) as H.
  rewrite A,B in H. apply H. apply terminal_grant;[reflexivity|exact G].
Qed.
Print Assumptions native_postscript.

(* The code in each prior change is untouched and the new run of line
   feeds follows the complete closing marker, including its new units. *)
Theorem closing_then_paragraph p kept extra feeds :
  let endWrite:=Change (before p++kept) [] extra (Tail []) in
  submitAll (before endWrite) 0 (postscript endWrite (copies feeds LF)) (Some (0,[])) =
     Some ((before p++kept)++extra++copies feeds LF).
Proof.
  cbn zeta. set (l:=before p++kept).
  pose proof (@native_postscript (Change l [] extra (Tail [])) (copies feeds LF)) as H.
  cbn [legal before after app length] in H|-*. rewrite !nil_tail,<-plus_n_O,!end_ok in H.
  rewrite nil_tail,app_assoc. apply H. auto.
Qed.
Print Assumptions closing_then_paragraph.

Require Import Transfer.
(* Saved and lazy history positions are equivalent observations. A plan
   holds the immutable spelling to which its positions belong. Undo never
   interprets an earlier plan at the most recently saved source. *)
Inductive EndPoint :=
| Published (raw:Text)
| Pending (base:Text) (changes:Plan).
Definition exact ep :=
  match ep with Published s=>s | Pending _ p=>after p end.
Definition owned ep :=
  match ep with Published _=>True | Pending s p=>s=before p /\ legal s 0 p end.
Definition resolve ep :=
  match ep with
  | Published s=>Some s
  | Pending s p=>submitAll s 0 p (Some (0,[]))
  end.
Lemma exact_replay ep : owned ep -> resolve ep=Some (exact ep).
Proof.
  destruct ep as [|s p];[reflexivity|]. intros [H L]. subst s. now apply native_all_edits.
Qed.
Definition move active back forward :=
  nativeTransfer false back forward (fun target=>
     match resolve target with
     | None=>None
     | Some s=>Some (s,Published active)
     end).
Theorem cross_save active prior past future : owned prior ->
  move active (prior::past) future =
     Some (exact prior,past,Published active::future) /\
  move (exact prior) (Published active::future) past =
     Some (active,future,Published (exact prior)::past).
Proof.
  intro H. split; [|reflexivity].
  unfold move,nativeTransfer. rewrite (exact_replay prior H). reflexivity.
Qed.
Theorem intermediate_version p feeds past future :
  legal (before p) 0 p ->
  let saved:=after p++copies feeds LF in
  let mid:=Pending (before p) p in
  move saved (mid::Published (before p)::past) future =
   Some (after p,Published (before p)::past,Published saved::future) /\
  move (after p) (Published (before p)::past) (Published saved::future) =
   Some (before p,past,Published (after p)::Published saved::future) /\
  move (before p) (Published (after p)::Published saved::future) past =
   Some (after p,Published saved::future,Published (before p)::past) /\
  move (after p) (Published saved::future) (Published (before p)::past) =
   Some (saved,future,Published (after p)::Published (before p)::past).
Proof.
  intro H. cbn zeta. split;[|repeat split].
  apply (proj1 (@cross_save (after p++copies feeds LF) (Pending (before p) p) (Published (before p)::past)
                           future (conj eq_refl H))).
Qed.
Print Assumptions cross_save.
Print Assumptions intermediate_version.

Require Import Rank Selection Rendering.
Lemma head_fits n a b target :
  n+(a+b)<=target -> fieldRoom target n a b=true.
Proof.
  intro H. assert (B:Nat.leb (a+b) (target-n)=true).
  { apply suffix_fits. now apply le_bool. }
  unfold fieldRoom.
  rewrite (leb_chain _ _ _ (le_plus a b) B). exact (suffix_fits _ _ _ B).
Qed.
Theorem output_size p limit : forall n,
  n+length (after p)<=limit -> outputSize limit n p=Some (n+length (after p)).
Proof.
  induction p as [tail|k x y rest IH]; intros n H.
  - cbn [outputSize]. change (n+length tail<=limit) in H.
    rewrite (suffix_fits _ _ _ (proj1 (le_bool _ _) H)). reflexivity.
  - cbn [outputSize after] in *. rewrite !length_app,assoc in H|-*.
    rewrite !assoc in H|-*.
    assert (G:n+(length k+length y)<=limit).
    { rewrite assoc. exact (trans (plus_left _ _) H). }
    rewrite (@head_fits n (length k) (length y) limit G). rewrite assoc. exact (IH _ H).
Qed.
Print Assumptions output_size.

Require Import ReplayProgram.
Theorem capture_rule provider expired sealed published :
  retainInput provider expired sealed published=true <->
  provider=true /\ expired=false /\ (sealed=false \/ published=true).
Proof. destruct provider,expired,sealed,published;cbn;intuition discriminate. Qed.
Theorem replay_rule sealed restore bound detached resolver :
  resolvePrior sealed restore bound detached resolver=true <->
  sealed=false /\ restore=true /\ bound=true /\ detached=true /\ resolver=true.
Proof. destruct sealed,restore,bound,detached,resolver;cbn;intuition discriminate. Qed.

(* Logical text and source spelling have different offsets. The same
   history record carries the two immutable roots with which its ranges
   were created. If a save has intervened, replay them independently. *)
Definition recoverPair base shown sourcePlan bodyPlan :=
  match submitAll base 0 sourcePlan (Some (0,[])),
        submitAll shown 0 bodyPlan (Some (0,[])) with
  | Some spelling,Some projection=>Some (spelling,projection)
  | _,_=>None
  end.
Theorem both_roots sourcePlan bodyPlan :
  legal (before sourcePlan) 0 sourcePlan ->
  legal (before bodyPlan) 0 bodyPlan ->
  recoverPair (before sourcePlan) (before bodyPlan) sourcePlan bodyPlan =
    Some (after sourcePlan,after bodyPlan).
Proof.
  intros S B. unfold recoverPair. now rewrite (native_all_edits _ S),(native_all_edits _ B).
Qed.
Theorem deferred_transfer sourcePlan bodyPlan active past future :
  legal (before sourcePlan) 0 sourcePlan ->
  legal (before bodyPlan) 0 bodyPlan ->
  let old:=(before sourcePlan,before bodyPlan) in
  let ep:=(after sourcePlan,after bodyPlan) in
  nativeTransfer false (old::past) future
      (fun target=>match recoverPair (fst target) (snd target) sourcePlan bodyPlan with
       | Some restored=>Some (restored,active)
       | None=>None end)
   =Some (ep,past,active::future).
Proof.
  intros S B. cbn zeta. unfold nativeTransfer. cbn [historyStep fst snd negb andb]. rewrite (both_roots _ _ S B).
  reflexivity.
Qed.
Print Assumptions replay_rule.
Print Assumptions deferred_transfer.
