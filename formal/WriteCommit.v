(* The specification uses exact ticket equality, independently of weak
   owner lookup and the machine counter. Both rejection exits preserve the
   live store at the point of rejection, including intervening writes. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Kernel Native NativeEdit IndexedRows Pieces
 Reload Lifetime Publication SourceCall SourceCallProgram HistoryEntry
 PlanProgram Endings WriteState WriteExec.
Set Implicit Arguments.

Definition liveAt (tx:Transaction) live :=
 match live with
 | None=>false
 | Some d=>if equalTicket (issued tx) (stamp d) then true else false
 end.
Lemma current_iff tx ok ready live :
 isCurrent tx ok ready live=true <->
 unchanged (issued tx) live /\ ok=true /\ ready=true.
Proof.
 unfold isCurrent,unchanged. destruct live as [d|];[|intuition discriminate].
 unfold nativeCurrent,ownerMatch,publishable.
 destruct (issued tx) as [g n], (stamp d) as [h i]. cbn [fst snd].
 split.
 - intro K. apply Damage.andb_iff in K as [A B].
   apply Damage.andb_iff in B as [B C]. apply Damage.andb_iff in B as [X Y].
   apply eqb_true in A,C. subst;auto.
 - intros [K [-> ->]]. injection K as K L. subst. now rewrite !self_equal.
Qed.
Lemma current_spec tx ok ready live :
 isCurrent tx ok ready live=andb (liveAt tx live) (andb ok ready).
Proof.
 assert (T:liveAt tx live=true <-> unchanged (issued tx) live).
 { unfold liveAt,unchanged. destruct live;[destruct (equalTicket _ _)|];intuition congruence. }
 pose proof (current_iff tx ok ready live) as H.
 destruct (isCurrent tx ok ready live),(liveAt tx live),ok,ready;cbn;intuition discriminate.
Qed.

Theorem load_exact limit old text rich :
 doLoad limit old text rich=replaceRoot limit (stamp old) (whole text rich []).
Proof. reflexivity. Qed.
Theorem reload_exact ceiling capacity old text rich saved mixed allow changes :
 soundRoot (image old) -> libraryValid saved ->
 doReload ceiling capacity old text rich saved mixed allow changes=
 replaceRoot ceiling (stamp old) (whole text rich (if mixed then text else [])).
Proof. intros H K. unfold doReload. now rewrite snapshot_reload. Qed.
Theorem import_exact s : importText s=whole s [] [].
Proof. reflexivity. Qed.
Theorem version_exact_root s : soundRoot s -> snapshotOf s=whole (content s) (cache s) [].
Proof. intro K. unfold snapshotOf,whole,soundRoot in *. now rewrite K. Qed.
Theorem serialized_iff s raw v :
 serializedText s raw=Some v <->
 (raw=content s \/ normalized raw=content s) /\ v=whole raw (cache s) [].
Proof.
 unfold serializedText,whole,nativeLoad. destruct (sameText _ _);[intuition congruence|].
 destruct (sameText _ _);intuition congruence.
Qed.

Definition installSpec cap tx (live:Live) rich text :=
 replaceRoot cap (issued tx) (whole text rich (endingBasis (basis tx))).
Theorem publish_exact cap tx ok live b rich :
 agrees b ->
 doPublish cap tx ok live b rich=
 if andb (liveAt tx live) ok then installSpec cap tx live rich (output b) else refuse live.
Proof.
 intro H. unfold doPublish. rewrite current_spec.
 unfold liveAt,installSpec,doInstall,agrees,whole in *. rewrite H.
 destruct live as [s|];[|reflexivity].
 destruct (equalTicket (issued tx) (stamp s)) as [E|N];[rewrite E;now destruct ok|reflexivity].
Qed.

Definition repaired (repair:Reconcile) tx text :=
 let old:=content (basis tx) in
 let b:=built text text (applied tx) in
 if reconcileRequired old text (map WriteState.receipt (applied tx)) then repair old b else b.
Definition authorized tx start :=
 andb (liveAt tx start) (andb (valid tx) (staged tx)).
Definition assembleSpec repair tx start :=
 if authorized tx start then
   match pending tx with
   | None=>None
   | Some (consumedAt,out)=>Some (repaired repair tx (out++skipn consumedAt (content (basis tx))))
   end
 else None.
Lemma assembly_exact repair tx live :
 consistency tx ->
 doAssemble repair tx (isCurrent tx (valid tx) (staged tx) live)=assembleSpec repair tx live.
Proof.
 intro H. rewrite current_spec. unfold assembleSpec,authorized,doAssemble.
 unfold consistency in H.
 destruct (liveAt tx live),(valid tx),(staged tx);try reflexivity.
 cbn [andb negb orb]. destruct (pending tx) as [[consumedAt out]|];[|reflexivity].
 cbn [nativeCommit] in *. rewrite (H _ eq_refl). reflexivity.
Qed.
Definition commitSpec cap repair r tx rich :=
 match assembleSpec repair tx (atStart r) with
 | None=>refuse (atStart r)
 | Some b=>if liveAt tx (atSwap r)
           then installSpec cap tx (atSwap r) rich (output b)
           else refuse (atSwap r)
 end.
Theorem commit_exact cap repair r tx rich :
 preservesTree repair -> consistency tx ->
 doCommit cap repair r tx rich=commitSpec cap repair r tx rich.
Proof.
 intros P H. unfold doCommit,commitSpec. rewrite assembly_exact by assumption.
 rewrite current_spec. fold (authorized tx (atStart r)).
 unfold assembleSpec. destruct (authorized tx (atStart r));[|reflexivity].
 destruct (pending tx) as [[k out]|];[|reflexivity].
 rewrite publish_exact.
 - now destruct (liveAt tx (atSwap r)).
 - unfold repaired. destruct (reconcileRequired _ _ _);[apply P|];reflexivity.
Qed.
Theorem stale_at_entry cap repair r tx rich :
 ~unchanged (issued tx) (atStart r) ->
 doCommit cap repair r tx rich=refuse (atStart r).
Proof.
 intro N. unfold doCommit. destruct (isCurrent _ _ _ _) eqn:C;[|reflexivity].
 apply current_iff in C;tauto.
Qed.
Theorem stale_at_swap cap repair r tx rich b :
 doAssemble repair tx (isCurrent tx (valid tx) (staged tx) (atStart r))=Some b ->
 ~unchanged (issued tx) (atSwap r) ->
 doCommit cap repair r tx rich=refuse (atSwap r).
Proof.
 intros A N. unfold doCommit. rewrite A. unfold doPublish.
 destruct (isCurrent _ _ true _) eqn:H;[|reflexivity].
 apply current_iff in H. tauto.
Qed.
Theorem no_second_publish cap repair r tx rich :
 doCommit cap repair r tx rich=refuse (atStart r) \/
 doCommit cap repair r tx rich=refuse (atSwap r) \/
 exists value, doCommit cap repair r tx rich=replaceRoot cap (issued tx) value /\
   unchanged (issued tx) (atStart r) /\ unchanged (issued tx) (atSwap r) /\
   valid tx=true /\ staged tx=true /\ precedes (issued tx) (bump cap (issued tx)).
Proof.
 unfold doCommit. destruct (isCurrent _ _ _ _) eqn:A;[|now left].
 destruct (doAssemble _ _ _) as [b|];[|now left].
 unfold doPublish. destruct (isCurrent _ true true _) eqn:B;[|now right;left].
 apply current_iff in A as [E [V T]]. apply current_iff in B as [F _].
 right;right. destruct (atSwap r) as [last|];[|contradiction].
 cbn [unchanged] in F. unfold doInstall. rewrite F.
 eexists. split;[reflexivity|]. repeat split;auto using advances.
Qed.

Lemma sealed_ready t r b :
 nativeCommit (content r) (pending (sealed t r b))=Some (output b).
Proof.
 cbn [sealed pending nativeCommit].
 assert (append_nil:forall xs:Text,xs++[]=xs) by (induction xs;cbn;congruence).
 pose proof (drop_prefix (content r) []) as U. rewrite !append_nil in U.
 now rewrite U,append_nil.
Qed.
Theorem restore_exact cap repair r doc v :
 doRestore cap repair r doc v=
 let tx:=touch (stamp doc) (image doc) in
 if liveAt tx (atStart r) then
   if liveAt tx (atSwap r) then
     replaceRoot cap (stamp doc) (rootState (content v) (Pieces.spelling v) (cache v) (endingBasis (image doc)))
   else refuse (atSwap r)
 else refuse (atStart r).
Proof.
 unfold doRestore. rewrite whole_proposal.
 unfold doCommit. rewrite current_spec.
 set (t:=sealed _ _ _).
 change (liveAt (touch (stamp doc) (image doc)) (atStart r)) with (liveAt t (atStart r)).
 change (liveAt (touch (stamp doc) (image doc)) (atSwap r)) with (liveAt t (atSwap r)).
 destruct (liveAt t (atStart r));[|reflexivity].
 unfold doAssemble. unfold t. cbn [valid staged basis orb andb negb].
 rewrite sealed_ready. cbn [sealed applied map WriteState.receipt].
 rewrite whole_receipt. unfold doPublish. rewrite current_spec.
 fold t. destruct (liveAt t (atSwap r)) eqn:E;[|reflexivity].
 unfold liveAt in E. destruct (atSwap r);[|discriminate].
 destruct (equalTicket _ _) as [K|];[|discriminate]. unfold doInstall. now rewrite <-K.
Qed.
Print Assumptions commit_exact.
Print Assumptions stale_at_swap.
Print Assumptions no_second_publish.
Print Assumptions restore_exact.
