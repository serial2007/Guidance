(* A loss of preedit geometry is not a cancellation. The held directed
   endpoints survive any number of provisional updates. A real
   content notification, different document, or different cursor revokes them. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor TypingProgram InputStream
 IMEProgram InputMethod DirectUpdate Functions IMEFrame.
Inductive Notice :=
 | Layout (showing:bool) | ChangeText (removed added:nat)
 | PreviewDamage (removed added:nat)
 | Cursor (sameDocument noSelection samePoint:bool).
Definition permits e :=
 match e with
 | Layout _=>true
 | ChangeText n k=>negb (expireComposition n k false)
 | PreviewDamage n k=>negb (expireComposition n k true)
 | Cursor a b c=>activeSelection true a b c end.
Definition ignores e:Prop :=
 match e with
 | Layout _=>True
 | ChangeText n k=>n=0 /\ k=0
 | PreviewDamage n k=>n=k
 | Cursor a b c=>a=true /\ b=true /\ c=true end.
Fixpoint held es :=
 match es with []=>true | e::t=>andb (permits e) (held t) end.
Fixpoint unchanged es :=
 match es with []=>True | e::t=>ignores e /\ unchanged t end.
Lemma provisional n k:
 permits (PreviewDamage n k)=true <->n=k.
Proof.
 unfold permits,expireComposition.
 destruct (Nat.eqb n k) eqn:E.
 - apply eqb_true in E. destruct (orb _ _);cbn;tauto.
 - split.
   + destruct n,k;cbn;try discriminate.
     all:cbn [Nat.eqb] in E;now rewrite E.
   + intro H;subst. rewrite NativeEdit.self_equal in E;discriminate.
Qed.
Theorem lifetime es : held es=true <-> unchanged es.
Proof.
 induction es as [|e es IH];[now split|].
 cbn [unchanged held]. pose proof (Damage.andb_iff (permits e) (held es)) as And.
 assert (X:permits e=true <->ignores e).
 { destruct e as [b|n k|n k|a b c].
   - now split.
   - destruct n,k;cbn;intuition discriminate.
   - apply provisional.
   - (cbn [permits ignores];unfold activeSelection;cbn;
       split;intro H;[apply Damage.andb_iff in H;destruct H as [K V];apply Damage.andb_iff in K;tauto|
         destruct H as [-> [-> ->]];reflexivity]). }
 tauto.
Qed.

Fixpoint previews n w :=
 match n with 0=>w | S k=>previews k (update w false true) end.
Lemma preview_selection n w : valid w ->
 valid (previews n w) /\ selection (previews n w)=selection w.
Proof.
 revert w. induction n;intros w V;[now split|].
 destruct (preedit_invariant w false true V) as [B [S _]].
 destruct (IHn _ B) as [K Q]. cbn [previews]. split;[exact K|now rewrite Q,S].
Qed.
Theorem any_projection n a writing :
 update (previews n (overlay a None)) writing false=overlay a None.
Proof.
 destruct (preview_selection n (overlay a None) I) as [B E].
 destruct (preedit_invariant _ writing false B) as [_ [_ [T _]]].
 cbn zeta in T. rewrite (T (or_intror eq_refl)),E. reflexivity.
Qed.
Theorem cancel limit d delta preview :
 let result:=invoke limit d (InputMethodCommit delta (Offset 0) EmptyString preview) in
 currentEnd result=currentEnd d /\ undoStack result=undoStack d /\
 redoStack result=redoStack d /\ clip result=clip d.
Proof. apply empty_commit_preserves_selection. Qed.
Theorem commit_after_previews limit d delta n v draft p updates :
 validCommit limit d delta n v draft p ->
 (v<>EmptyString \/ erased p<>0) ->
 let selection:=previews updates (overlay (attentionOf (currentEnd d)) None) in
 update selection true false=overlay (attentionOf (currentEnd d)) None /\
 let next:=invoke limit d (InputMethodCommit delta n v draft) in
 next=outcome d p v draft /\ currentEnd (invoke limit next StepBack)=currentEnd d /\
 invoke limit (invoke limit next StepBack) StepForward=placeDraft next EmptyString.
Proof.
 intros C W. split;[apply any_projection|exact (@committed limit d delta n v draft p C W)].
Qed.
