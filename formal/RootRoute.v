(* Damage begins in a non-list root paragraph and can run across
   any number of frames. The same normalized interval is inspected
   by extent and the fallback closedRun, including its last block. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender FragmentState FragmentReplay TableState
 TableHistoryProgram WholeReplay AuthoringProgram.

Definition entersFrame rows :=
 exists pre b post, rows=pre++b::post /\ inRoot b=false.
Lemma rejected_prefix pre b post :
 inRoot b=false ->
 (forall n,rootCount (pre++b::post) n=0) /\
 closedRows (pre++b::post)=false.
Proof.
 intro H. induction pre as [|r more [C D]].
 - cbn. rewrite H. split;reflexivity.
 - cbn [app]. split.
   + intro n. change (rootCount (r::(more++b::post)) n=0).
     specialize (C (S n)). destruct (more++b::post) as [|t rest] eqn:E.
     * destruct more;discriminate.
     * cbn [rootCount]. destruct (orb _ _);[reflexivity|exact C].
   + cbn [closedRows]. rewrite D.
     destruct (inRoot r),(hasReplacement r),(objectScan (formats r)),(blockIndex r);reflexivity.
Qed.
Theorem both_attempts rows :
 entersFrame rows -> rootExtent rows=0 /\ closedRoot rows=false.
Proof.
 intros [pre [b [post [-> H]]]]. destruct (rejected_prefix pre b post H) as [C D].
 split;[exact (C 0)|]. destruct pre;exact D.
Qed.
Theorem root_to_table old new grouped retryAllowed rank :
 entersFrame old \/ entersFrame new ->
 rootRankChoice old new grouped retryAllowed rank=None.
Proof.
 unfold rootRankChoice,localRoot. intros [E|E];apply both_attempts in E as [C D];
 rewrite C,D;destruct grouped,retryAllowed;cbn;try reflexivity;
 destruct (rootExtent old), (closedRoot old);reflexivity.
Qed.

(* The document selection uses no endpoint counts as cursor positions.
   In particular oldCount can be zero if extent returned its failure
   sentinel and no closed interval was available. *)
Theorem frame_inverse old new grouped retryAllowed rank h tail first rows_
        a p x y n m pair oldId liveId saved current src dst :
 entersFrame old \/ entersFrame new ->
 match rootRankChoice old new grouped retryAllowed rank with
 | Some _=>False
 | None=>wholeCycle (shown (first::rows_) (requireSide pair) current liveId x y)
     (make h tail a p n m pair saved oldId::src) dst=
   Some (project first rows_ x y (requireSide pair) current liveId,dst,
         make h tail (caret h tail a p) (caret h tail a p) n m pair saved oldId::src)
 end.
Proof.
 intro E. rewrite root_to_table by exact E. apply whole_roundtrip.
Qed.

(* Closed runs with object replacement characters require every format
   to be self-contained. An indexed image also fails this guard. *)
Fixpoint selfContained (xs:list RunInfo) :=
 match xs with
 | []=>True
 | f::rest=>indexed f=false /\
    (objectType f=true -> imageFormat f=true) /\ selfContained rest end.
Theorem object_scan_exact xs : objectScan xs=true <-> selfContained xs.
Proof.
 induction xs as [|[i o m] rest IH];[split;[intro;exact I|reflexivity]|].
 destruct i,o,m;cbn;intuition discriminate.
Qed.
Theorem all_objects prefix block suffix :
 hasReplacement block=true ->
 closedRoot (prefix++block::suffix)=true ->
 selfContained (formats block).
Proof.
 intro H. assert (aux:closedRows (prefix++block::suffix)=true ->
                       objectScan (formats block)=true).
 { induction prefix as [|a t IH].
   - cbn [app closedRows]. rewrite H.
     destruct (objectScan _);[reflexivity|]. destruct (orb _ _);discriminate.
   - cbn [app closedRows]. destruct (inRoot a),(hasReplacement a),(objectScan (formats a)),(blockIndex a);try discriminate.
     all: exact IH. }
 destruct prefix;intro C;apply object_scan_exact,aux,C.
Qed.
Print Assumptions root_to_table.
Print Assumptions frame_inverse.
Print Assumptions all_objects.
