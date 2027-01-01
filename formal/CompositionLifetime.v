(* A loss of preedit geometry is not a cancellation. The held directed
   endpoints survive any number of provisional updates. A content
   notification, different document, or different cursor revokes them. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor TypingProgram InputStream
 IMEProgram InputMethod DirectUpdate Functions IMEFrame.
Inductive Notice :=
 | Layout (showing:bool) | ChangeText (removed added:nat)
 | Cursor (sameDocument noSelection samePoint:bool).
Definition permits e :=
 match e with
 | Layout _=>true
 | ChangeText n k=>negb (expireComposition n k)
 | Cursor a b c=>activeSelection true a b c end.
Definition ignores e:Prop :=
 match e with
 | Layout _=>True
 | ChangeText n k=>n=0 /\ k=0
 | Cursor a b c=>a=true /\ b=true /\ c=true end.
Fixpoint held es :=
 match es with []=>true | e::t=>andb (permits e) (held t) end.
Fixpoint unchanged es :=
 match es with []=>True | e::t=>ignores e /\ unchanged t end.
Theorem lifetime es : held es=true <-> unchanged es.
Proof.
 induction es as [|e es IH];[now split|].
 cbn [unchanged held]. split.
 - intro H. apply Damage.andb_iff in H as [P T]. split;[|now apply IH].
   destruct e as [b|[|n] [|k]|a b c];try exact I;try discriminate;try now split.
   now destruct a,b,c;cbn in *;intuition discriminate.
 - intros [H T]. apply Damage.andb_iff. split;[|now apply IH].
   destruct e;cbn [ignores] in H;try reflexivity.
   + destruct H as [-> ->]. reflexivity.
   + destruct H as [-> [-> ->]]. reflexivity.
Qed.
Theorem irreversible prefix e tail : ~ignores e -> held (prefix++e::tail)=false.
Proof.
 intro H. induction prefix as [|v p IH].
 - cbn [app]. destruct (held (e::tail)) eqn:K;[|reflexivity]. apply lifetime in K. exfalso. exact (H (proj1 K)).
 - cbn [app held]. rewrite IH. now destruct (permits v).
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
Print Assumptions lifetime.
Print Assumptions any_projection.
Print Assumptions commit_after_previews.
