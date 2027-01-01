(* The accumulated spelling and the history of surviving raw units
   advance together. Offsets are those of the current private spelling,
   not the old document's offsets and not a textual diff. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering Native NativeEdit StringEditor
 Selection Restriction Rank Balance Damage Reload Outside SourceCall
 PageProgram PageUpdate PageSplice IntermediateSeams.
Require Commands SourceSurvival SeamReparse.

Fixpoint advance p y rs :=
 match p with
 | Tail _=>rs
 | Change k d v t=>
    let start:=y+length k in
    advance t (start+length v) (project start (length d) (length v) rs)
 end.

Lemma untouched_prefix p : forall y rs i x,
 i<y -> (owns (advance p y rs) i x <-> owns rs i x).
Proof.
 induction p as [r|k d v t IH];intros y rs i x L;[reflexivity|].
 cbn [advance]. assert (H:i<y+length k) by exact (trans L (plus_left _ _)).
 rewrite IH by exact (trans H (plus_left _ _)). rewrite retained_iff. split.
 - intros [[A _]|[z [E _]]];[exact A|]. subst i. exfalso.
   exact (separate H (trans (plus_left _ _) (plus_left _ _))).
 - auto.
Qed.
Lemma untouched_suffix start n m rs i x :
 owns (project start n m rs) (start+m+i) x <-> owns rs (start+n+i) x.
Proof.
 rewrite retained_iff. split.
 - intros [[_ L]|[z [E G]]].
   + exfalso. exact (separate L (trans (plus_left _ _) (plus_left _ _))).
   + assert (K:i=z) by now rewrite <-(sub_plus (start+m) i),E,sub_plus.
     now subst z.
 - intro G. right. exists i. auto.
Qed.

Theorem shifted_units p : forall i j,
 relocate p i=Some j -> forall y rs x,
 (owns (advance p y rs) (y+j) x <-> owns rs (y+i) x).
Proof.
 induction p as [r|k d v t IH];intros i j H y rs x;cbn [relocate] in H.
 - destruct (Nat.ltb _ _);[|discriminate]. injection H as <-. reflexivity.
 - cbn [advance]. destruct (Nat.ltb i (length k)) eqn:K.
   + injection H as <-. apply le_bool in K. rewrite untouched_prefix.
     * rewrite retained_iff. split.
       -- intros [[A _]|[z [E _]]];[exact A|].
          pose proof (@plus_mono y _ _ K) as B. rewrite E in B. exfalso.
          exact (separate B (trans (plus_left _ _) (plus_left _ _))).
       -- intro A. left. split;[exact A|now apply plus_mono].
     * exact (trans (@plus_mono y _ _ K) (plus_left _ _)).
   + destruct (Nat.ltb i (length k+length d)) eqn:N;[discriminate|].
     destruct (relocate t _) as [z|] eqn:U;[|discriminate]. injection H as <-.
     rewrite !assoc,(IH _ _ U),untouched_suffix,<- (assoc y),<- (assoc y).
     rewrite (split_order _ _ (less_true _ _ N)). reflexivity.
Qed.

(* A newly serialized run has no old unit even when the old and new
   glyphs are identical. Subsequent changes preserve that absence. *)
Theorem authored k d v t y rs i x :
 i<length (v:Text) ->
 ~owns (advance (Change k d v t) y rs) (y+length k+i) x.
Proof.
 intro L. cbn [advance]. pose proof (@plus_mono (y+length k) _ _ L) as R.
 rewrite untouched_prefix by exact R. apply authored_hole;[apply plus_left|exact R].
Qed.

Lemma written base cap p : forall prefix rs,
 SourceSurvival.Written base (prefix++before p) rs ->
 length (prefix++before p)<=cap ->
 privateReady cap prefix p ->
 SourceSurvival.Written base (prefix++after p) (advance p (length prefix) rs).
Proof.
 induction p as [r|k d v t IH];intros prefix rs W H Ready;[exact W|].
 cbn [before] in H,W. destruct Ready as [[F [A [B _]]] R].
 rewrite (app_assoc prefix k) in W,H.
 pose proof (@Commands.full_intent cap (prefix++k) d (before t) v H F A B) as C.
 pose proof (SourceSurvival.submit _ _ _ _ _ _ _ _ W C) as U. rewrite sub_plus in U.
 cbn [after advance]. rewrite !app_assoc in U,F|-*.
 rewrite <-!length_app,app_assoc. apply IH;[exact U|exact F|].
 rewrite <-app_assoc. exact R.
Qed.

Theorem next_root base cap p old rs :
 before p=old -> SourceSurvival.Written base old rs ->
 length old<=cap -> privateReady cap [] p ->
 SourceSurvival.RetainedAfter base (after p) (advance p 0 rs).
Proof.
 intros <- W L H.
 pose proof (written base cap p [] rs W L H) as N.
 split;[exact N|]. split;[exact (proj2 (SourceSurvival.history _ _ _ N))|].
 split;[intro read;exact (SeamReparse.rebuilt read (after p))|].
 intros pages a z g P G.
 exact (SourceSurvival.preserved_and_disjoint _ _ _ _ _ _ _ N P G).
Qed.
Print Assumptions next_root.
Print Assumptions shifted_units.
Print Assumptions authored.

Require AdjacentOwners.
Definition sameOrigins (rs ts:list OwnerPath.Run) :=
 forall i x,owns rs i x <-> owns ts i x.

Lemma project_congr a n m rs ts :
 sameOrigins rs ts -> sameOrigins (project a n m rs) (project a n m ts).
Proof.
 intros H i x. rewrite !retained_iff. split.
 - intros [[G B]|[d [E G]]].
   + left. split;[apply H|];assumption.
   + right. exists d. split;[exact E|now apply H].
 - intros [[G B]|[d [E G]]].
   + left. split;[apply H|];assumption.
   + right. exists d. split;[exact E|now apply H].
Qed.
Lemma advance_congr p : forall y rs ts,
 sameOrigins rs ts -> sameOrigins (advance p y rs) (advance p y ts).
Proof.
 induction p;intros y rs ts H;[exact H|]. cbn [advance]. apply IHp,project_congr,H.
Qed.

Lemma fused_origin y d e v w rs :
 sameOrigins (project (y+v) e w (project y d v rs)) (project y (d+e) (v+w) rs).
Proof.
 intros i x. rewrite !retained_iff,!assoc. split.
 - intros [[[ [A B]|[j [E G]]] T]|[j [E G]]].
   + now left.
   + subst i. exfalso. exact (separate T (plus_left _ _)).
   + right. exists j. split;[exact E|].
     rewrite <-(assoc (y+v)) in G. rewrite <-(assoc (y+d)).
     now apply untouched_suffix in G.
 - intros [[G L]|[j [E G]]].
   + left. split;[now left|exact (trans L (plus_left _ _))].
   + right. exists j. split;[exact E|].
     rewrite <-(assoc (y+d)) in G. rewrite <-(assoc (y+v)).
     now apply untouched_suffix.
Qed.
Theorem packed_origins p : forall y rs,
 sameOrigins (advance (AdjacentOwners.pack p) y rs) (advance p y rs).
Proof.
 induction p as [r|k d v t IH];intros y rs;[intros i x;reflexivity|].
 cbn [AdjacentOwners.pack]. destruct (AdjacentOwners.pack t) as [r|[|c l] e w u].
 - apply IH.
 - cbn [AdjacentOwners.put advance]. rewrite !length_app,assoc.
   intros i x. rewrite <- (IH _ _ i x). cbn [advance length Nat.add]. rewrite <-plus_n_O.
   symmetry. apply advance_congr,fused_origin.
 - apply IH.
Qed.
Print Assumptions packed_origins.

(* GapWriter runs on the old immutable coordinates even when its
   storage-only middle is empty. It need not assume that a new QString
   consists solely of paired surrogates to preserve raw provenance. *)
Lemma grant_run base capacity p : forall initial prefix rs,
 apart initial p ->
 NativeEdit.legal (prefix++before p) (length prefix) p ->
 SourceSurvival.Written base (prefix++before p) rs ->
 length (prefix++before p)<=capacity ->
 length prefix+peak p<=capacity ->
 SourceSurvival.Written base (prefix++after p) (advance p (length prefix) rs).
Proof.
 induction p as [r|k d v t IH];intros initial prefix rs J L W Size Peak;[exact W|].
 destruct J as [_ Rest]. destruct L as [A [B T]]. cbn [before] in A,B,T,W,Size.
 cbn [peak] in Peak. rewrite !assoc,max_size in Peak.
 destruct Peak as [M P]. assert (Fit:length ((prefix++k)++v++before t)<=capacity).
 { now rewrite !length_app,!assoc. }
 rewrite (app_assoc prefix k) in A,B,W,Size. rewrite <-length_app in A,B.
 pose proof (@Commands.full_intent capacity (prefix++k) d (before t) v Size Fit A B) as C.
 pose proof (SourceSurvival.submit _ _ _ _ _ _ _ _ W C) as U. rewrite sub_plus in U.
 cbn [after advance]. rewrite !app_assoc in U,Fit. rewrite !app_assoc,<-!length_app.
 apply (IH false);try assumption.
 - rewrite !app_assoc,<-!length_app in T. exact (transport_prefix _ Rest _ _ T).
 - now rewrite !length_app.
Qed.
Theorem bounded_root base capacity p old rs :
 before p=old ->SourceSurvival.Written base old rs ->
 length old<=capacity -> peak p<=capacity ->NativeEdit.legal old 0 p ->
 let next:=advance (AdjacentOwners.pack p) 0 rs in
 SourceSurvival.RetainedAfter base (after p) next /\
 sameOrigins next (advance p 0 rs).
Proof.
 intros E W Size Fit L next.
 destruct (AdjacentOwners.packing p) as [B [A [_ [_ Leg]]]].
 rewrite E in B. pose proof (Leg _ _ L) as T.
 rewrite <-B in W,Size,T.
 pose proof (grant_run base capacity (AdjacentOwners.pack p) true [] rs
     (AdjacentOwners.packed_apart p) T W Size (trans (AdjacentOwners.packed_peak p) Fit)) as N.
 change (SourceSurvival.Written base (after (AdjacentOwners.pack p)) next) in N.
 rewrite A in N.
 split;[|apply packed_origins]. split;[exact N|].
 split;[exact (proj2 (SourceSurvival.history _ _ _ N))|].
 split;[intro read;exact (SeamReparse.rebuilt read (after p))|].
 intros pages a z g Q G. exact (SourceSurvival.preserved_and_disjoint _ _ _ _ _ _ _ N Q G).
Qed.
Print Assumptions bounded_root.
