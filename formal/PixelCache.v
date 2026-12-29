(* One observable display position, arbitrary immutable request identities.
   Sharing a decoded file does not authorize publishing at a second
   occurrence. A resize changes the display ticket but not the file.
   The equality of identities models live shared ownership groups. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Rendering Schedule NativeEdit FrameProgram.
Set Implicit Arguments.

Record Binding := bound {
  resource:nat; embedded:nat; instance:nat; slot:nat; target:nat
}.
(* Lookup is at the issued key. Equality of immutable binding identities
   implies equality of the stored embedded image key as well. *)
Definition validReply live job :=
  acceptTile (Nat.eqb (resource live) (resource job))
          (andb (Nat.eqb (instance live) (instance job))
            (andb (Nat.eqb (embedded live) (embedded job))
                  (Nat.eqb (slot live) (slot job))))
          (Nat.eqb (resource live) (resource job))
          (Nat.eqb (target live) (target job)).
Theorem only_current live job : validReply live job=true <-> live=job.
Proof.
  unfold validReply,acceptTile. split.
  - intro H. apply delivery_requires_current in H. destruct H as [A [K [_ D]]].
    destruct (Nat.eqb (instance live) (instance job)) eqn:B;[|discriminate].
    destruct (Nat.eqb (embedded live) (embedded job)) eqn:C;[|discriminate].
    cbn [andb] in K.
    apply eqb_true in A,B,C,D,K. destruct live,job. cbn in *. now subst.
  - intro H. now rewrite H,!self_equal.
Qed.

(* The job payload is whichever pixels the decoder returned. The test
   below cannot inspect its contents. The logical image is tagged with
   its source, slot and target, independent of cache capacity. *)
Section Cache.
Context {Image:Type}.
Record Copy := tile { origin:Binding; pixels:Image }.
Record Entry := entry { demand:option Binding; displayed:option Copy }.
Definition emptyEntry := entry None None.
Definition complete (prior:Entry) (job:Binding) (value:option Image) :=
  match demand prior with
  | None=>prior
  | Some live=>
    if validReply live job then
      entry (Some live) (match value with Some pic=>Some (tile job pic) | None=>None end)
    else prior
  end.
Theorem installs_live live old pixels :
  complete (entry (Some live) old) live (Some pixels)=
    entry (Some live) (Some (tile live pixels)).
Proof.
  unfold complete. cbn [demand]. now rewrite (proj2 (only_current live live) eq_refl).
Qed.
Theorem stale_preserves prior job value :
  demand prior<>Some job -> complete prior job value=prior.
Proof.
  unfold complete. destruct (demand prior) as [live|];[|reflexivity].
  destruct (validReply live job) eqn:E; [|reflexivity].
  apply only_current in E. now subst.
Qed.
Theorem duplicate_result prior job value :
  complete (complete prior job value) job value=complete prior job value.
Proof.
  destruct prior as [[live|] copy];[|reflexivity].
  cbn [complete demand]. destruct (validReply live job) eqn:E; cbn [complete demand];
    now rewrite E.
Qed.
Theorem rebound old live pic value :
  instance old<>instance live ->
  complete (entry (Some live) pic) old value=entry (Some live) pic.
Proof. intro N. apply stale_preserves. cbn [demand]. congruence. Qed.

(* A previous size may be a preview of the SAME resource until its
   requested reduction arrives. It cannot be an exact hit at another
   size. A resource rebind always discards the former preview. *)
Definition rebind prior next :=
  match demand prior with
  | Some old =>
      entry (Some next) (if andb (Nat.eqb (slot next) (slot old))
                              (preserve true (Nat.eqb (resource next) (resource old))
                                             (Nat.eqb (embedded next) (embedded old)))
                         then displayed prior else None)
  | None=>entry (Some next) None
  end.
Definition belongs s :=
  match demand s,displayed s with
  | Some live, Some hit =>
    resource live=resource (origin hit) /\ embedded live=embedded (origin hit) /\
    slot live=slot (origin hit)
  | None,Some _=>False
  | _,_=>True
  end.
Definition exactHit s :=
  match demand s, displayed s with
  | Some live,Some hit=>if Nat.eqb (target live) (target (origin hit)) then Some hit else None
  | _,_=>None end.
Theorem correct_hit s hit : belongs s -> exactHit s=Some hit ->
  exists live, demand s=Some live /\ resource live=resource (origin hit) /\
    embedded live=embedded (origin hit) /\ slot live=slot (origin hit) /\
    target live=target (origin hit).
Proof.
  destruct s as [[live|] [stored|]];cbn [belongs exactHit demand displayed];try discriminate.
  destruct (Nat.eqb _ _) eqn:T;[|discriminate]. apply eqb_true in T.
  intros [A [B C]] H. injection H as H. subst stored. exists live. auto.
Qed.
Theorem survives_bind s b : belongs s -> belongs (rebind s b).
Proof.
  destruct s as [[old|] [stored|]];cbn [belongs rebind demand displayed];try tauto.
  all: destruct (Nat.eqb (resource b) _) eqn:R, (Nat.eqb (slot b) _) eqn:K,
        (Nat.eqb (embedded b) _) eqn:M; cbn [preserve andb];auto.
  apply eqb_true in R,K,M. now rewrite R,K,M.
Qed.
Theorem survives_reply s j v : belongs s -> belongs (complete s j v).
Proof.
  intro B. unfold complete. destruct (demand s) as [live|];[|assumption].
  destruct (validReply live j) eqn:E;[|assumption].
  apply only_current in E. subst j. destruct v;cbn [belongs origin displayed demand];auto.
Qed.
Inductive Event :=
| Bind (request:Binding)
| Decode (ticket:Binding) (value:option Image)
| Forget.
Definition handle s e :=
  match e with Bind b => rebind s b | Decode j v=>complete s j v | Forget=>emptyEntry end.
Fixpoint execute s events :=
  match events with []=>s | e::rest=>execute (handle s e) rest end.
Theorem arbitrary_replies events : forall s, belongs s -> belongs (execute s events).
Proof.
  induction events as [|e es IH];intros s H; [assumption|].
  apply IH. destruct e;cbn [handle];[now apply survives_bind|now apply survives_reply|constructor].
Qed.
End Cache.
Print Assumptions arbitrary_replies.
Print Assumptions correct_hit.
Print Assumptions installs_live.


(* Frame installation plans removals using an immutable list of keys.
   During a visibility callback another display, a clear, an edit or a
   new frame may supersede this scan. No removal has yet happened. *)
Section Retention.
Context {Image:Type}.
Definition Cache := nat -> @Entry Image.
Definition discard (s:Cache) key : Cache :=
  fun query=>if Nat.eqb query key then emptyEntry else s query.
Fixpoint plan (visible:nat->bool) keys :=
  match keys with
  | []=>[]
  | k::tail => if visible k then plan visible tail else k::plan visible tail
  end.
Fixpoint removeMany (s:Cache) keys :=
  match keys with []=>s | k::tail=>removeMany (discard s k) tail end.
Fixpoint has keys (q:nat) :=
  match keys with []=>false | k::tail=>orb (Nat.eqb q k) (has tail q) end.
Theorem planned visible keys q :
  has (plan visible keys) q=andb (has keys q) (negb (visible q)).
Proof.
  induction keys as [|k keys IH];[reflexivity|].
  cbn [plan has]. destruct (Nat.eqb q k) eqn:H.
  - apply eqb_true in H. subst k. destruct (visible q) eqn:V.
    + rewrite IH. now destruct (has keys q).
    + cbn [has]. now rewrite self_equal.
  - destruct (visible k); [exact IH|]. cbn [has]. now rewrite H,IH.
Qed.
Lemma removed keys q : forall (s:Cache),
  removeMany s keys q=if has keys q then emptyEntry else s q.
Proof.
  induction keys as [|k keys IH];intro s;[reflexivity|].
  cbn [removeMany has]. rewrite IH. unfold discard.
  now destruct (Nat.eqb q k), (has keys q).
Qed.
Definition install visible keys (latest:Cache) fresh ticket :=
  if canPrune fresh ticket then removeMany latest (plan visible keys)
  else latest.
Theorem uninterrupted visible keys latest q :
  has keys q=true ->
  install visible keys latest true true q=if visible q then latest q else emptyEntry.
Proof.
  intro H. unfold install. cbn [canPrune negb orb]. rewrite removed,planned,H. now destruct (visible q).
Qed.
Theorem interrupted visible keys latest fresh ticket :
  fresh=false \/ ticket=false -> install visible keys latest fresh ticket=latest.
Proof. destruct fresh,ticket;cbn;intuition discriminate. Qed.
Theorem only_pruned visible keys latest q fresh ticket :
  install visible keys latest fresh ticket q<>latest q ->
    fresh=true /\ ticket=true /\ has keys q=true /\ visible q=false /\
    install visible keys latest fresh ticket q=emptyEntry.
Proof.
  unfold install. destruct fresh,ticket;cbn [canPrune negb orb];try contradiction.
  rewrite removed,planned. destruct (has keys q),(visible q);simpl;intuition.
Qed.
End Retention.
Print Assumptions uninterrupted.
Print Assumptions interrupted.
Print Assumptions only_pruned.


(* File admission is separate from the binding guard. A still-live file
   may populate the native pool even if its former occurrence was removed.
   None means a missing weak binding, not an instruction to erase a slot. *)
Section FileCompletion.
Context {Image:Type}.
Definition completeFile (s:@Entry Image) ticket value pinned registered stamp :=
  if acceptFile pinned registered stamp then
    match ticket with Some b=>complete s b value | None=>s end
  else s.
Lemma file_gate a b c :
  acceptFile a b c=true <-> a=true /\ b=true /\ c=true.
Proof. destruct a,b,c;cbn;intuition discriminate. Qed.
Theorem published_reduction s ticket value pinned registered stamp :
  completeFile s ticket value pinned registered stamp<>s ->
  pinned=true /\ registered=true /\ stamp=true /\
  exists b,ticket=Some b /\ demand s=Some b.
Proof.
  unfold completeFile. destruct (acceptFile _ _ _) eqn:F;[|contradiction].
  destruct ticket as [b|];[|contradiction]. apply file_gate in F.
  destruct F as [A [B C]]. intro N.
  assert (D:demand s=Some b).
  { unfold complete in N. destruct (demand s) as [live|]; [|contradiction].
    destruct (validReply live b) eqn:T;[|contradiction].
    apply only_current in T. now subst. }
  repeat split;auto. exists b. now split.
Qed.
Theorem file_and_slot_progress live old value :
  completeFile (entry (Some live) old) (Some live) (Some value) true true true =
  entry (Some live) (Some (tile live value)).
Proof. apply installs_live. Qed.
End FileCompletion.
Print Assumptions published_reduction.
Print Assumptions file_and_slot_progress.

(* Fix an arbitrary external source. The bit at each position records
   membership of that source, not the number of qimage references.
   A different file at the same position can never decrement this count
   twice. Iteration order and repeated release requests are unrestricted. *)
Fixpoint members (bits:list bool) :=
  match bits with []=>0 | b::tail=>if b then S (members tail) else members tail end.
Fixpoint setMember (bits:list bool) key value :=
  match bits,key with
  | [],_ => []
  | _::tail,0 => value::tail
  | b::tail,S k => b::setMember tail k value
  end.
Fixpoint memberAt bits key :=
  match bits,key with
  | [],_=>false
  | b::_,0=>b
  | _::tail,S k=>memberAt tail k
  end.
Theorem reference_count bits key :
  memberAt bits key=true ->
  members bits=S (members (setMember bits key false)).
Proof.
  revert key. induction bits as [|b tail IH];intros [|k] H;try discriminate.
  - cbn [memberAt] in H. now subst.
  - cbn [members setMember]. rewrite (IH k H). now destruct b.
Qed.
Theorem exact_release bits key registered :
  memberAt bits key=true ->
  let count:=members bits in
  releaseOriginal true (Nat.eqb (Nat.pred count) 0) registered=true <->
  registered=true /\ members (setMember bits key false)=0.
Proof.
  intro H. cbn zeta. rewrite (reference_count bits key H).
  destruct registered,(members (setMember bits key false)); cbn; intuition discriminate.
Qed.
Print Assumptions exact_release.
