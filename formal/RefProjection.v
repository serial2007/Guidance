(* One call to Editor::installDefinition. The candidate observations are
   supplied by the block index, binding and parser. No assumption that a
   candidate is well formed, has a distinct label, or changes length.
   Text positions are logical UTF-16 offsets in the current presentation.
   Atomic application of a single valid block fragment is the Qt boundary. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering Rank Balance NativeEdit Restriction
  RefHistoryProgram RefHistory RefProjectionProgram.
Set Implicit Arguments.

(* The selected source range, not the old screen text, supplies '['.
   A bound grid slot and an ordinary row have different owners. *)
Lemma bracket_read s :
  bracket s=true <-> exists left right:Text, s=left++91::right.
Proof.
  induction s as [|x xs IH].
  - split;[discriminate|]. intros [[|a l] [r E]];discriminate.
  - cbn [bracket]. destruct (Nat.eqb x 91) eqn:E.
    + apply eqb_true in E. subst. split;[intro;exists [],xs;reflexivity|reflexivity].
    + cbn [orb]. split.
      * intro H. destruct (proj1 IH H) as [l [r K]]. exists (x::l),r. now rewrite K.
      * intros [[|a l] [r K]].
        -- injection K as A B. subst x. discriminate.
        -- injection K as A B. apply IH. exists l,r. exact B.
Qed.
Theorem admitted source c :
  accepts source c=true ->
  visited c=true /\ definition c=false /\ inCode c=false /\
  bound c=true /\ (grid c=true \/ fenced c=false) /\
  first c=bodyStart c /\ stop c=bodyStart c+length (units (previous c)) /\
  (exists l r,sourceField source c=l++91::r) /\
  decoded c=true /\ blocks c=1 /\ broken c=false /\
  (repaired c=true \/ same (units (fresh c)) (units (previous c))=false \/ sameInline c=false).
Proof.
  unfold accepts,admissible.
  destruct (visited c);[|discriminate].
  destruct (definition c);[discriminate|]. destruct (inCode c);[discriminate|].
  cbn [orb andb].
  destruct (grid c) eqn:G;
    destruct (bound c);try discriminate;
    destruct (Nat.eqb (first c) (bodyStart c)) eqn:L;try discriminate;
    destruct (Nat.eqb (stop c) _) eqn:R;try discriminate.
  all: destruct (fenced c);try discriminate.
  all: destruct (bracket _) eqn:B;[|discriminate];
       destruct (decoded c);[|discriminate];
       destruct (Nat.eqb (blocks c) _) eqn:N;[|discriminate];
       destruct (broken c);[discriminate|].
  all: apply eqb_true in L,R,N;apply bracket_read in B;
    destruct (repaired c), (same _ _), (sameInline c);try discriminate;
    intros;repeat split;auto.
Qed.
Theorem same_appearance source c :
  repaired c=false -> units (fresh c)=units (previous c) -> sameInline c=true ->
  result source c=previous c.
Proof.
  intros A B C. unfold result. destruct (accepts source c) eqn:G;[|reflexivity].
  destruct (admitted source c G) as [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ K]]]]]]]]]]].
  assert (R:forall t:Text, same t t=true).
  { induction t;[reflexivity|]. cbn [same]. now rewrite self_equal,IHt. }
  rewrite B,R,A,C in K. intuition discriminate.
Qed.
Theorem keeps_style source c : repaired c=false ->
  paragraph (result source c)=paragraph (previous c).
Proof.
  intro H. unfold result,resultBlock. now rewrite H;destruct (accepts _ _).
Qed.
Print Assumptions admitted.

(* The same list of accepted ranks is used for history and replacement.
   There are no duplicate targets and no current/noncurrent ambiguity. *)
Lemma job_bounds source cs :
  forall rank offset,
  increasing (map index (gather source rank offset cs)) /\
  forall n, member n (map index (gather source rank offset cs)) ->
    rank<=n /\ n<rank+length cs.
Proof.
  induction cs as [|c rest IH];intros r p.
  - cbn;tauto.
  - cbn [gather]. destruct (IH (S r) (p+length (priorText c))) as [I B].
    cbn [length]. rewrite <-plus_n_Sm.
    destruct (accepts source c) eqn:A.
    + cbn [map index]. split.
      * split;[intros y H;apply (proj1 (B y H))|exact I].
      * intros n [E|H].
        -- subst n. split;[constructor|apply le_n_S,plus_left].
        -- destruct (B n H). split;[eapply trans;[apply le_S,le_n|exact H0]|exact H1].
    + split;[exact I|]. intros n M. destruct (B n M).
      split;[eapply trans;[apply le_S,le_n|eassumption]|assumption].
Qed.
Definition ranksFor source xs := map index (gather source 0 0 xs).
Theorem covered_once source xs start count :
  let ranks:=ranksFor source xs in
  let deps:=extraRanks start count (length xs) (map (@Some nat) ranks) in
  increasing ranks /\ increasing deps /\
  forall n, member n deps <-> member n ranks /\ (n<start \/ start+count<=n).
Proof.
  intros ranks deps.
  destruct (job_bounds source xs 0 0) as [K V].
  destruct (normalized_intervals start count (length xs) (map (@Some nat) ranks)) as [I F].
  split;[assumption|]. split;[assumption|]. intro n.
  assert (S:forall r:list nat, member (Some n) (map (@Some nat) r) <-> member n r).
  { induction r as [|a r IH];[cbn;tauto|].
    cbn [member map]. assert (Some n=Some a <-> n=a) by (split;congruence). tauto. }
  specialize (F n). specialize (S ranks). fold ranks in V. specialize (V n).
  cbn [Nat.add] in V. unfold deps. tauto.
Qed.
Print Assumptions covered_once.

Definition visible cs := flat_map priorText cs.
Definition projected source cs := flat_map (finalText source) cs.
Lemma flat_join {A B} (f:A->list B) l r :
  flat_map f (l++r)=flat_map f l++flat_map f r.
Proof.
  induction l;[reflexivity|]. cbn [app flat_map]. now rewrite IHl,app_assoc.
Qed.
(* All earlier character offsets remain valid as the later dependents
   are changed. The terminator of a cell is itself outside every write. *)
Theorem reverse_exact source cs : forall n (left right:Text),
  applyReverse (gather source n (length left) cs)
     (left++visible cs++right) =
  left++projected source cs++right.
Proof.
  unfold visible,projected.
  induction cs as [|c cs IH];intros n left right;[reflexivity|].
  cbn [gather flat_map]. rewrite <-length_app.
  rewrite <-(app_assoc (priorText c)),(app_assoc left (priorText c)).
  unfold finalText at 1. unfold result at 1.
  destruct (accepts source c) eqn:A.
  - cbn [applyReverse begin removed replacement]. rewrite IH.
    unfold priorText,rowBody.
    rewrite <-!(app_assoc left),<-!app_assoc.
    rewrite write_exact. reflexivity.
  - rewrite IH. unfold priorText,rowBody. now rewrite <-!app_assoc.
Qed.
Print Assumptions reverse_exact.

(* A table boundary and an invalid neighbour both force the other side
   or the root. The left neighbour wins if both can be retained. *)
Theorem edge_order p f :
  let e:=chooseSeam p f in
  match e with
  | Previous c=>p=Some c /\ grid c=false /\ covered e=2 /\ rightWidth e=0
  | Following c=>f=Some c /\ grid c=false /\ covered e=2 /\ leftWidth e=0 /\
      (p=None \/ exists t,p=Some t /\ grid t=true)
  | Root=>covered e=1 /\ leftWidth e=0 /\ rightWidth e=0 /\
      (p=None \/ exists t,p=Some t /\ grid t=true) /\
      (f=None \/ exists t,f=Some t /\ grid t=true)
  end.
Proof.
  destruct p as [u|], f as [v|];
    cbn [chooseSeam pickLeft pickRight available inTable];
    try destruct (grid u) eqn:U;try destruct (grid v) eqn:V;
    cbn [pickRight negb andb];repeat split;eauto.
Qed.

(* This is the actual range removed from the already updated visible
   mirror, with arbitrary separator units (including frame sentinels). *)
Lemma remove_left c prefix sep d suffix :
  removeInk (Previous c) (length prefix+1) (length d)
    (prefix++sep::d++suffix) = prefix++suffix.
Proof.
  unfold removeInk. cbn [leftWidth rightWidth].
  rewrite <-plus_n_O, <-plus_n_Sm, <-plus_n_O.
  replace (S (length prefix)-1) with (length prefix) by now destruct (length prefix).
  change (splice (prefix++sep::d++suffix) (length prefix) (S (length prefix+length d)-length prefix) []=prefix++suffix).
  rewrite plus_n_Sm,sub_plus.
  change (splice (prefix++(sep::d)++suffix) (length prefix) (length (sep::d)) []=prefix++suffix).
  now rewrite write_exact.
Qed.
Lemma remove_right c prefix d sep suffix :
  removeInk (Following c) (length prefix) (length d)
    (prefix++d++sep::suffix) = prefix++suffix.
Proof.
  unfold removeInk. cbn [leftWidth rightWidth].
  replace (length prefix-0) with (length prefix) by now destruct (length prefix).
  rewrite <-plus_n_Sm,<-plus_n_O,plus_n_Sm,sub_plus.
  replace (S (length d)) with (length (d++[sep])) by
    (rewrite length_app;cbn [length];now rewrite <-plus_n_Sm,<-plus_n_O).
  change (splice (prefix++d++[sep]++suffix) (length prefix) (length (d++[sep])) []=prefix++suffix).
  now rewrite (app_assoc d),write_exact.
Qed.
Lemma remove_root prefix d suffix :
  removeInk Root (length prefix) (length d) (prefix++d++suffix) = prefix++suffix.
Proof.
  unfold removeInk. cbn [leftWidth rightWidth]. rewrite <-plus_n_O.
  replace (length prefix-0) with (length prefix) by now destruct (length prefix).
  now rewrite sub_plus,write_exact.
Qed.
Print Assumptions edge_order.

(* A definition returned by the candidate index is rejected by the very
   first guard. Its other observations are not consulted. *)
Definition hidden d sep :=
  candidate true true false false false false 0 0 0 0 0 d false 0 false false d false sep.
Definition core edge d sep :=
  match edge with
  | Previous c=>c::hidden d sep::[]
  | Following c=>hidden d sep::c::[]
  | Root=>[hidden d sep]
  end.
Definition closingUnit edge sep :=
  match edge with Following c=>boundaryUnit c | _=>sep end.
Definition currentPosition source edge pre :=
  match edge with
  | Previous c=>length (projected source pre++units (result source c))+1
  | _=>length (projected source pre)
  end.
Definition installation source edge d sep pre post :=
  let all:=pre++core edge d sep++post in
  let dependencies:=gather source 0 0 all in
  removeInk edge (currentPosition source edge pre) (length (units d))
    (applyReverse dependencies (visible all)).
Theorem mirror_after_updates source cs :
  applyReverse (gather source 0 0 cs) (visible cs)=projected source cs.
Proof.
  pose proof (reverse_exact source cs 0 [] []) as H.
  assert (L:forall t:Text,t++[]=t) by (induction t;cbn;congruence).
  rewrite !L in H. exact H.
Qed.
Theorem installed_text source standard edge d sep pre post :
  installation source edge d sep pre post =
    projected source pre ++ units (retained source standard edge) ++
      closingUnit edge sep :: projected source post.
Proof.
  unfold installation. rewrite mirror_after_updates.
  assert (B:finalText source (hidden d sep)=units d++[sep]) by reflexivity.
  unfold projected at 1. rewrite flat_join,flat_join.
  change (removeInk edge (currentPosition source edge pre) (length (units d))
    (projected source pre ++ flat_map (finalText source) (core edge d sep) ++
      projected source post) = projected source pre ++ units (retained source standard edge) ++ closingUnit edge sep :: projected source post).
  destruct edge as [c|c|];cbn [core flat_map currentPosition retained closingUnit];
    rewrite B;unfold finalText;repeat rewrite <-app_assoc;cbn [app].
  - rewrite (app_assoc (projected source pre) (units _)),
            (app_assoc (projected source pre) (units _)).
    apply remove_left.
  - apply remove_right.
  - apply remove_root.
Qed.
Print Assumptions installed_text.

(* The neighbours have already been filtered by pickLeft/pickRight.
   This identity includes a surviving row whose OWN link was changed.
   Its post-update style, not its original face or the definition marker,
   is retained. The primary interval itself is a single history span. *)
Definition clientsAt source phase :=
  match phase with Final=>result source | Old | Live=>previous end.
Lemma keep_units x plan phase :
  unitsAt phase (includeUnchanged x plan)=x::unitsAt phase plan.
Proof. now destruct plan. Qed.
Lemma add_units source phase cs more :
  unitsAt phase (addClients source cs more) =
    map (clientsAt source phase) cs ++ unitsAt phase more.
Proof.
  induction cs as [|c rest IH];[reflexivity|].
  cbn [addClients map app].
  destruct (accepts source c) eqn:K.
  - cbn [unitsAt app]. rewrite IH. destruct phase;[reflexivity|reflexivity|].
    unfold clientsAt,result. now rewrite K.
  - rewrite keep_units,IH. destruct phase;[reflexivity|reflexivity|].
    unfold clientsAt,result. now rewrite K.
Qed.
Definition restoredRows edge before pre post :=
  map previous pre++centre edge before++map previous post.
Definition installedRows source standard edge pre post :=
  map (result source) pre++retained source standard edge::map (result source) post.
Theorem snapshot_images source standard edge before typed pre post :
  let plan:=historyPlan source standard edge before typed pre post in
  unitsAt Old plan=restoredRows edge before pre post /\
  unitsAt Live plan=restoredRows edge typed pre post /\
  unitsAt Final plan=installedRows source standard edge pre post.
Proof.
  cbn zeta. unfold historyPlan. rewrite !add_units. cbn [unitsAt choose].
  rewrite !add_units. cbn [unitsAt clientsAt].
  assert (E:forall xs:list Block, xs++[]=xs) by (induction xs;cbn;congruence).
  rewrite !E. repeat split.
Qed.
Theorem one_entry source standard edge before typed pre post :
  let plan:=historyPlan source standard edge before typed pre post in
  let command:=register 0 0 plan in
  let now:=installedRows source standard edge pre post in
  let old:=restoredRows edge before pre post in
  let redo:=captureInverse 0 0 command now in
  replayParts command now=old /\
  replayParts redo old=now /\
  captureInverse 0 0 redo old=command.
Proof.
  intros plan command current original inverse.
  destruct (snapshot_images source standard edge before typed pre post) as [A [_ B]].
  fold plan in A,B. fold current in B. fold original in A.
  pose proof (one_undo_one_redo plan) as E.
  cbn zeta in E. fold command in E. rewrite B in E. fold inverse in E.
  destruct E as [R [I F]]. now rewrite R,A in *.
Qed.
Print Assumptions one_entry.

(* Exact membership in the reverse loop: positions before the target
   cannot steal the target's rank even when all labels are identical. *)
Lemma at_rank source pre c post : forall n offset,
  member (n+length pre) (map index (gather source n offset (pre++c::post))) <->
   accepts source c=true.
Proof.
  induction pre as [|b xs IH];intros n off.
  - cbn [length app gather]. rewrite <-plus_n_O.
    destruct (job_bounds source post (S n) (off+length (priorText c))) as [_ B].
    assert (N:~ member n (map index (gather source (S n) (off+length (priorText c)) post))).
    { intro H. pose proof (proj1 (B n H)) as Q.
      apply le_bool in Q. change (Nat.ltb n n=true) in Q. now rewrite never_self in Q. }
    destruct (accepts source c);cbn [map index member]; intuition discriminate.
  - cbn [length app gather]. rewrite <-plus_n_Sm.
    specialize (IH (S n) (off+length (priorText b))).
    assert (E:S (n+length xs)<>n).
    { intro K. pose proof (le_n_S _ _ (plus_left n (length xs))) as L. rewrite K in L.
      apply le_bool in L. change (Nat.ltb n n=true) in L. now rewrite never_self in L. }
    destruct (accepts source b);[cbn [map index member]|exact IH].
    cbn [Nat.add] in IH. tauto.
Qed.
Theorem exact_dependents source pre c post start count :
  let cs:=pre++c::post in
  let rest:=extraRanks start count (length cs) (map (@Some nat) (ranksFor source cs)) in
  member (length pre) rest <->
   accepts source c=true /\ (length pre<start \/ start+count<=length pre).
Proof.
  intros cs rest. pose proof (proj2 (proj2 (covered_once source cs start count)) (length pre)) as E.
  fold rest in E. pose proof (at_rank source pre c post 0 0) as P.
  change (member (length pre) (ranksFor source cs) <-> accepts source c=true) in P. tauto.
Qed.
Print Assumptions exact_dependents.

Lemma unchanged_cursor x plan n :
  snapshot Old Final n (includeUnchanged x plan) = snapshot Old Final (S n) plan.
Proof.
  destruct plan;[reflexivity|]. cbn [includeUnchanged snapshot length]. now rewrite <-plus_n_Sm.
Qed.
Lemma client_ranks source cs more : forall n offset,
  map (@rank Block) (snapshot Old Final n (addClients source cs more)) =
    map index (gather source n offset cs) ++ map (@rank Block) (snapshot Old Final (n+length cs) more).
Proof.
  induction cs as [|c rest IH];intros n off.
  - cbn [map app addClients length gather]. now rewrite <-plus_n_O.
  - cbn [addClients gather length]. rewrite <-plus_n_Sm.
    specialize (IH (S n) (off+length (priorText c))).
    destruct (accepts source c).
    + cbn [snapshot map rank app index length choose]. rewrite <-!plus_n_Sm,<-!plus_n_O. f_equal. exact IH.
    + rewrite unchanged_cursor. exact IH.
Qed.
Lemma arity edge d pre :
  firstRow edge (pre+leftWidth edge)=pre /\ covered edge=length (centre edge d).
Proof.
  destruct edge;cbn [leftWidth firstRow covered centre length];
  rewrite ?(StringEditor.comm pre);cbn;now destruct pre.
Qed.
Theorem exact_snapshot_ranks source standard edge old typed pre post offset :
  let plan:=historyPlan source standard edge old typed pre post in
  let start:=firstRow edge (length pre+leftWidth edge) in
  let count:=covered edge in
  map (@rank Block) (register 0 0 plan)=
     ranksFor source pre++start::map index (gather source (start+count) offset post).
Proof.
  intros plan start count. unfold plan,historyPlan,start,count.
  destruct (arity edge old (length pre)) as [A B]. rewrite A,B,registration.
  rewrite (client_ranks _ pre _ 0 0).
  cbn [snapshot map rank length choose].
  rewrite <-plus_n_O, (client_ranks _ post _ _ offset).
  cbn [snapshot map rank Nat.add]. unfold ranksFor.
  assert (R:forall xs:list nat, xs++[]=xs) by (induction xs;cbn;congruence).
  now rewrite R.
Qed.
Print Assumptions exact_snapshot_ranks.

(* Every genuine changed reference produces a job. No test on the name,
   URL, the document size, or whether the label came before its target. *)
Theorem changed_reference source c :
  visited c=true -> definition c=false -> inCode c=false ->
  bound c=true -> (grid c=true \/ fenced c=false) ->
  first c=bodyStart c -> stop c=bodyStart c+length (units (previous c)) ->
  bracket (sourceField source c)=true -> decoded c=true ->
  blocks c=1 -> broken c=false ->
  (repaired c=true \/ same (units (fresh c)) (units (previous c))=false \/ sameInline c=false) ->
  accepts source c=true.
Proof.
  intros A B C D E F G H I J K L. unfold accepts,admissible.
  rewrite A,B,C,D,F,G,H,I,J,K,!self_equal.
  assert (P:andb (andb (negb (repaired c))
            (same (units (fresh c)) (units (previous c)))) (sameInline c)=false).
  { destruct L as [L|[L|L]];rewrite L;[reflexivity|now destruct (repaired c)|].
    now destruct (andb (negb (repaired c)) (same _ _)). }
  rewrite P. destruct E as [E|E];rewrite E;[reflexivity|now destruct (grid c)].
Qed.

Lemma reverse_join js more :
  reverseEvents (js++more)=reverseEvents more++reverseEvents js.
Proof.
  induction js as [|j rest IH].
  - cbn [app reverseEvents]. induction (reverseEvents more);cbn;congruence.
  - cbn [app reverseEvents]. now rewrite IH,app_assoc.
Qed.
Lemma gather_join source pre post :
  forall n p, gather source n p (pre++post) =
    gather source n p pre++
    gather source (n+length pre) (p+length (visible pre)) post.
Proof.
  unfold visible. induction pre as [|c xs IH];intros n p.
  - cbn [gather flat_map length app]. now rewrite <-!plus_n_O.
  - cbn [app gather length flat_map]. rewrite length_app,StringEditor.assoc,<-plus_n_Sm.
    destruct (accepts source c);cbn [app];rewrite IH;reflexivity.
Qed.
Definition phaseEnd source standard edge location count :=
  let a:=location-leftWidth edge in let z:=location+count+rightWidth edge in
  let b:=retained source standard edge in
  Remove a z::SetFormat (paragraph b) (initial b)::UpdateText a (z-a) 0::
  UpdateIndex a 0::RefreshGutter::Reflow::Invalidate::Bind::SyncTools::[].

(* SetFormat denotes the resulting paragraph and marker, including the
   case in which neither native setter needs to execute. *)
Theorem order_at_every_client source standard edge def location size pre c post :
  let all:=gather source 0 0 (pre++c::post) in
  let left:=gather source 0 0 pre in
  let r:=length pre in let p:=length (visible pre) in
  let right:=gather source (S r) (p+length (priorText c)) post in
  let w:=length (units (resultBlock c)) in
  let own:=if accepts source c then
    ReplaceBlock r::UpdateText p (length (rowBody c)) w::UpdateIndex p w::[]
    else [] in
  trace source standard edge def all location size =
    Fold (firstRow edge def) (covered edge) 1::Dependents (map index all)::
    reverseEvents right++own++reverseEvents left++phaseEnd source standard edge location size.
Proof.
  cbn zeta. unfold trace,phaseEnd. rewrite gather_join,reverse_join.
  cbn [Nat.add]. destruct (accepts source c) eqn:E.
  - rewrite <-!app_assoc. cbn [gather]. rewrite E.
    cbn [reverseEvents jobEvents index begin removed replacement]. now rewrite <-!app_assoc.
  - cbn [gather]. rewrite E. now rewrite <-!app_assoc.
Qed.
Print Assumptions order_at_every_client.
Print Assumptions changed_reference.
