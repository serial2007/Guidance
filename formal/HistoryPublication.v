(* A history endpoint and the emitted owner wires refer to one current
   body. A later restore takes its root and raw occurrences from the
   exact endpoint reached by compact replay. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor Native NativeEdit
 Rank Balance Selection Restriction Damage Origins Pieces Reload Lifetime
 WriteState WriteExec WriteCommit OwnerVersions FragmentState FragmentReplay
 HistorySelection RefHistoryProgram RefHistory SeriesProgram SeriesProjection
 SparseReplay DirectedHistory HistoryWalk RestoreVersion.
Require SourceSurvival SeamReparse PageSplice PageProvenance TraceHistory
 ReceiptSelection ReceiptProgram ReceiptPublication OwnerAcceptance CapturedRows BoundPublication.

Record Session:=session {
 doc:Version; compact:Stacks HeadState; full:Stacks Image
}.
Definition blocks s:=rowsOf (current (compact s)).
Definition invariant base ceiling capacity s :=
 consistent base ceiling capacity (doc s) (compact s) (full s).
Definition reverse s:=session (doc s) (swap (compact s)) (swap (full s)).
Definition checkpoint v rows point:=endpoint v (restorePoint rows point).
Definition initial base rich ticket rows point:=
 let v:=OwnerVersions.version (storeAt ticket (whole base rich []))
        (PageProvenance.origin (length base)) in
 let i:=image rows (checkpoint v rows point) in
 session v (stacks i [] []) (stacks i [] []).

Lemma checkpoint_ready v rows point : ready (image rows (checkpoint v rows point)).
Proof. split;apply minR. Qed.
Theorem cold base rich t rows point ceiling capacity :
 Lifetime.legal ceiling t ->length base<=capacity ->
 invariant base ceiling capacity (initial base rich t rows point).
Proof.
 intros T L. unfold initial,invariant,consistent. cbv zeta.
 split.
 - split;[exact T|]. split;[reflexivity|]. split;[exact L|constructor].
 - split;[reflexivity|]. split;[|split;exact I].
   split;[reflexivity|]. split;constructor;apply checkpoint_ready.
Qed.

Definition committed ceiling v c bs offer :=
 advanceVersion ceiling v (OwnerVersions.rich c)
  (OwnerVersions.projected v bs (OwnerAcceptance.payload offer)).
Definition author k p s next c :=
 CapturedRows.bind k p (blocks s) next c.
Definition corresponding k mode next bs offer :=
 forall b,ReceiptSelection.member b bs ->
 let wire:=OwnerAcceptance.payload offer b in
 map (CapturedRows.contents k) (CapturedRows.owners next b)=
   map (CapturedRows.contents k) (snd (CapturedRows.imported k b wire)) /\
 map (CapturedRows.typed k mode) (CapturedRows.owners next b)=
   map (CapturedRows.typed k mode) (snd (CapturedRows.imported k b wire)) /\
 (forall a z y q,ReceiptSelection.matches b a z y q ->
    ReceiptProgram.newStart b<=y /\ q<=ReceiptProgram.newEnd b).
Definition exact_delivery base limit capacity ceiling k p s next c bs offer w :=
 let command:=author k p s next c in
 delivered base limit capacity ceiling (doc s) command bs (OwnerAcceptance.payload offer) w /\
 corresponding k (pure c) next bs offer /\
 ReceiptProgram.covered (OwnerVersions.view command)=lastUnit next.

Lemma observed_write base limit capacity ceiling k p s next c bs offer :
 invariant base ceiling capacity s ->
 authority limit capacity (doc s) (author k p s next c) bs offer ->
 exact_delivery base limit capacity ceiling k p s next c bs offer
   (committed ceiling (doc s) (author k p s next c) bs offer).
Proof.
 intros [V _] A.
 pose proof (write_version _ _ _ _ _ _ _ _ V A) as D.
 split;[exact D|]. split.
 - intros b M wire.
   destruct D as [_ [_ [_ [Effect _]]]].
   destruct (proj1 Effect b M) as [_ [F _]]. split.
   + exact (CapturedRows.full_payload k (pure c) p next b wire F).
   + split;[exact (CapturedRows.retained_columns k (pure c) p next b wire F)|].
     unfold ReceiptSelection.matches. tauto.
 - pose proof (proj1 A) as G.
   pose proof (proj1 (proj2 (proj2 (ReceiptSelection.plan_provenance _ _ _ _ _ G)))) as E.
   rewrite E. exact (CapturedRows.extent_exact p next).
Qed.

Definition branch historyCap s q w point :=
 let rows:=unitsAt Final q in let side:=checkpoint w rows point in
 session w (record historyCap (compact s) q side)
           (snapshot historyCap (full s) (image rows side)).
Theorem attach base ceiling capacity s w historyCap q point :
 invariant base ceiling capacity s ->validVersion base ceiling capacity w ->
 TraceHistory.transition (blocks s) q ->
 let t:=branch historyCap s q w point in
 invariant base ceiling capacity t /\ blocks t=unitsAt Final q /\
 future (compact t)=[] /\
 cursorOf (sideOf (current (compact t)))=restorePoint (unitsAt Final q) point.
Proof.
 intros [V [B [E [P _]]]] W T t.
 destruct (new_branch historyCap _ _ q _ E T (checkpoint_ready w (unitsAt Final q) point)) as [M K].
 split.
 - split;[exact W|]. split;[reflexivity|]. split;[exact M|].
   split;[|exact I]. apply keep_stored. split;[|exact P].
   rewrite <-(proj1 E). exact (bound_saved _ _ _ _ _ V B).
 - split.
   + unfold blocks,t,branch. cbn [compact]. rewrite (proj1 M). reflexivity.
   + split;[exact K|reflexivity].
Qed.
Definition coalesced s rows w point :=
 let i:=image rows (checkpoint w rows point) in
 session w (extend (compact s) i) (extend (full s) i).
Theorem continue base ceiling capacity s w pre x y post h old oldSide tail sealed fresh point :
 invariant base ceiling capacity s ->validVersion base ceiling capacity w ->
 blocks s=pre++x::post ->
 past (compact s)=savedSide [span (atRank h) old (nextWidth h)] oldSide::tail ->
 splitAt h (length pre) true 1 1 sealed fresh false=false ->
 let t:=coalesced s (pre++y::post) w point in
 invariant base ceiling capacity t /\ past (compact t)=past (compact s) /\ future (compact t)=[].
Proof.
 intros [_ [_ [E [P _]]]] W L H M t. split;[|auto].
 split;[exact W|]. split;[reflexivity|]. split;[|exact (conj P I)].
 exact (grouped _ _ _ _ y _ _ _ _ _ _ _ _ E L H M (checkpoint_ready w _ point)).
Qed.
Print Assumptions observed_write.
Print Assumptions attach.
Print Assumptions continue.

Definition orient undo s := if undo:bool then s else reverse s.
Lemma oriented base ceiling capacity undo s :
 invariant base ceiling capacity s ->invariant base ceiling capacity (orient undo s).
Proof. intro I. destruct undo;[exact I|exact (RestoreVersion.reverse _ _ _ _ _ _ I)]. Qed.
Lemma orient_doc undo s:doc (orient undo s)=doc s.
Proof. now destruct undo. Qed.
Lemma orient_blocks undo s:blocks (orient undo s)=blocks s.
Proof. now destruct undo. Qed.

Definition allowed permit s :=
 match past (compact s) with
 | []=>false
 | cmd::_=>orderedParts (length (blocks s)) 0 0 (parts cmd) permit end.
Definition roll ceiling undo n permit s :=
 let src:=orient undo s in
 if allowed permit src then
   let dst:=play n permit (compact src) in
   orient undo (session (restored ceiling (doc src) (current dst)) dst (pop n (full src)))
 else s.
Definition lease s obs :=
 unchanged (stamp (store (doc s))) (atStart obs) /\
 unchanged (stamp (store (doc s))) (atSwap obs).

Theorem replay_checked base ceiling capacity undo n permit s obs corr :
 invariant base ceiling capacity s ->
 (allowed permit (orient undo s)=true ->lease s obs) ->
 let t:=roll ceiling undo n permit s in
 invariant base ceiling capacity t /\
 (allowed permit (orient undo s)=false -> t=s /\
     play n permit (compact (orient undo s))=compact (orient undo s)) /\
 (allowed permit (orient undo s)=true ->
   doRestore ceiling corr obs (store (doc s)) (versionOf (sideOf (current (compact t))))=
      (true,Some (store (doc t))) /\
   precedes (stamp (store (doc s))) (stamp (store (doc t))) /\
   (forall read,SeamReparse.Reparsed read (raw (doc t)))).
Proof.
 intros I K. pose proof (oriented _ _ _ undo s I) as U.
 unfold roll. set (src:=orient undo s) in *.
 destruct (allowed permit src) eqn:A.
 - destruct (K eq_refl) as [X Y].
   unfold allowed in A. destruct (past (compact src)) as [|h tail] eqn:P;[discriminate|].
   assert (J:doc src=doc s) by apply orient_doc.
   rewrite <-J in X,Y.
   destruct (replay_one _ _ _ _ _ _ n permit corr obs h tail U P A X Y) as [Restore [Q R]].
   split;[apply oriented;exact Q|]. split;[discriminate|]. intro.
   rewrite orient_doc. rewrite J in Restore,R|-*. destruct undo;exact (conj Restore R).
 - split;[exact I|]. split;[|discriminate]. intro. split;[reflexivity|].
   unfold allowed in A. destruct (past (compact src)) as [|h tail] eqn:P.
   + unfold play. now rewrite P.
   + exact (refused _ _ _ _ _ P A).
Qed.
Print Assumptions replay_checked.
