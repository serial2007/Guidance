(* Discharge the no-footer shortcut for the publication step. Both
   source staging and recovery use the actually applied deltas and
   produce one version, even when the legacy records must move. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Native NativeEdit Rendering StringEditor
 Rank Balance Selection Restriction Damage IndexedRows Pieces Reload Lifetime
 WriteState WriteExec WriteCommit WriteStage GapProgram GapProgress GapLineage
 IntermediateSeams FooterEnvelope FooterCommit StageLineage.
Require FooterAnchors SourceCall.

Definition transfer env old plan b :=
 let chosen:=selectedRepair env old b in
 agrees chosen /\ changes chosen=changes b /\
 (output chosen=output b \/
  exists g f rs q,reached env old b=Some (g,f) /\
    acceptedFields env g f=Some rs /\ resolve env old b=Some q /\
    before q=output b /\ after q=output chosen /\
    NativeEdit.legal (output b) 0 q /\
    output chosen=revised env plan g f /\
    FooterAnchors.contract (positionsOf (reader env) g) (positionsOf (reader env) f)
                           (FooterEnvelope.interior f) plan (maximum env)).

Definition stagedBody tx text:=built text text (applied tx).
Definition root env doc target tx rich:=
 whole (output (selectedRepair env (content doc) (stagedBody tx target))) rich (endingBasis doc).
Lemma actual_commit env ceiling obs ticket doc target tx rich plan :
 finished ticket doc target tx ->
 realizes (content doc) (stagedBody tx target) plan ->
 unchanged ticket (atStart obs) -> unchanged ticket (atSwap obs) ->
 transfer env (content doc) plan (stagedBody tx target) /\
 doCommit ceiling (repair env) obs tx rich=
   replaceRoot ceiling ticket (root env doc target tx rich).
Proof.
 intros [I [B [V [S [N T]]]]] L X Y.
 assert (A:isCurrent tx (valid tx) (staged tx) (atStart obs)=true).
 { apply current_iff. rewrite I. auto. }
 assert (Z:liveAt tx (atSwap obs)=true).
 { unfold liveAt. rewrite I. destruct (atSwap obs);[|contradiction].
   destruct (SourceCall.equalTicket _ _);[reflexivity|]. unfold unchanged in Y. congruence. }
 pose proof (FooterCommit.projected env _ _ _ L eq_refl) as P.
 split;[exact P|]. unfold doCommit. rewrite A. unfold doAssemble. rewrite S,B,N,T.
 change (doPublish ceiling tx true (atSwap obs)
   (selectedRepair env (content doc) (stagedBody tx target)) rich=
   replaceRoot ceiling ticket (root env doc target tx rich)).
 rewrite publish_exact by exact (proj1 P). rewrite Z. unfold installSpec. now rewrite I,B.
Qed.

Theorem staged_exact env cap ceiling obs ticket doc mapped n gs ranges diff target b rich :
 soundRoot doc ->
 doStage cap (touch ticket doc) mapped n gs ranges diff target=Some b ->
 unchanged ticket (atStart obs) -> unchanged ticket (atSwap obs) ->
 exists plan,realizes (content doc) b plan /\ transfer env (content doc) plan b /\
   doCommit ceiling (repair env) obs (sealed ticket doc b) rich=
    replaceRoot ceiling ticket (whole (output (selectedRepair env (content doc) b)) rich (endingBasis doc)).
Proof.
 intros D H X Y.
 destruct (StageLineage.stage _ _ _ _ _ _ _ _ _ H) as [plan L].
 destruct (stage_exact cap (touch ticket doc) mapped n gs ranges diff target b D H) as [_ [_ [U V]]].
 assert (F:finished ticket doc target (sealed ticket doc b)).
 { unfold finished. rewrite sealed_ready,U. repeat split. exact V. }
 assert (E:stagedBody (sealed ticket doc b) target=b).
 { destruct b as [text storage notes]. cbn [output tree] in U,V. now subst. }
 exists plan. split;[exact L|].
 pose proof (actual_commit env ceiling obs ticket doc target (sealed ticket doc b) rich plan F) as Q.
 unfold root in Q. rewrite E in Q. exact (Q L X Y).
Qed.

Theorem gaps_exact env cap ceiling obs ticket doc xs rich :
 soundRoot doc -> authorizedInputs (content doc) ticket 0 xs ->
 length (content doc)<=cap ->peak (plan (content doc) 0 xs)<=cap ->
 unchanged ticket (atStart obs) ->unchanged ticket (atSwap obs) ->
 exists tx realized,
   assemble cap ticket doc xs 0 [] (content doc) []=Some tx /\
   realizes (content doc) (stagedBody tx (nextText doc xs)) realized /\
   transfer env (content doc) realized (stagedBody tx (nextText doc xs)) /\
   publishGaps cap ceiling (repair env) obs ticket doc xs rich=
    Some (replaceRoot ceiling ticket (root env doc (nextText doc xs) tx rich)).
Proof.
 intros D G L H X Y.
 destruct (complete cap ticket doc xs 0 [] [] G L H) as [tx [E T]].
 destruct (true_positions cap ticket doc xs 0 [] [] tx G E) as [p [B [F I]]].
 assert (R:realizes (content doc) (stagedBody tx (nextText doc xs)) p).
 { exact (conj B (conj F I)). }
 destruct (actual_commit env ceiling obs ticket doc _ tx rich p T R X Y) as [C A].
 exists tx,p. split;[exact E|]. split;[exact R|]. split;[exact C|].
 unfold publishGaps,soundRoot in *. cbn [skipn app] in E. now rewrite D,E,A.
Qed.
Print Assumptions staged_exact.
Print Assumptions gaps_exact.
