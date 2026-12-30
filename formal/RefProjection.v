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
(* Variable-width scopes. A section has a first physical block on
   either side and an arbitrary tail, including no continuation at all.
   Inputs to the recognizer remain observations of the actual source,
   not claims that a skipped row could not have changed. *)
Lemma scalar_specialization def code grid bound begin valid fence text dec k broken was eq same :
  admissible def code grid bound begin valid fence text dec k broken was eq same =
  andb (Nat.eqb k 1) (groupAllowed false def code grid bound begin valid fence text
             dec 1 1 broken (negb was) eq same).
Proof.
  unfold admissible,groupAllowed.
  change (orb false def) with def.
  destruct (orb def code);[now destruct (Nat.eqb k 1)|].
  destruct grid;repeat match goal with
    | |- context[if ?b then _ else _] => destruct b eqn:?
    end;now destruct dec,(Nat.eqb k 1),broken.
Qed.
Lemma extends_only_adjacent valid table inCode hidden bound begins ends fenced listGap past start :
  neighborEdge valid table inCode hidden bound begins ends fenced listGap past start=true <->
   valid=true /\ table=false /\ inCode=false /\ hidden=false /\ bound=true /\
   begins=true /\ ends=true /\ fenced=false /\ (start=S past \/ listGap=true).
Proof.
  unfold neighborEdge.
  destruct valid,table,inCode,hidden,bound,begins,ends,fenced;cbn [andb orb negb];
    try solve [intuition discriminate].
  destruct (Nat.eqb (S past) start) eqn:E.
  - apply eqb_true in E. subst. intuition.
  - assert (N:start<>S past) by (intro Q;subst;rewrite self_equal in E;discriminate).
    cbn [orb]. intuition.
Qed.
Theorem group_admitted source g :
  needsUpdate source g=true ->
  wasVisited g=true /\ alreadySeen g=false /\ isDefinition g=false /\ isCode g=false /\
  hasBinding g=true /\ (isGrid g=true \/ isFenced g=false) /\
  alignedFirst g=true /\ alignedLast g=true /\
  (exists l r,spelling source g=l++91::r) /\ wasRead g=true /\
  (priorWidth g=1 -> errorRow (newHead g)=false).
Proof.
  unfold needsUpdate,groupAllowed.
  destruct (wasVisited g);[|discriminate]. destruct (alreadySeen g);[discriminate|].
  destruct (isDefinition g);[discriminate|]. destruct (isCode g);[discriminate|].
  cbn [andb orb].
  destruct (isGrid g) eqn:G;destruct (hasBinding g), (alignedFirst g), (alignedLast g),
       (isFenced g);try discriminate.
  all:destruct (bracket _) eqn:H;[|discriminate];apply bracket_read in H;
      destruct (wasRead g);[|discriminate];intro A;repeat split;auto.
  all:intro W;rewrite W in A;destruct (errorRow _);[discriminate|reflexivity].
Qed.

Lemma carried_length xs ys :
  length (carryAll xs ys)=length ys.
Proof.
  revert xs;induction ys as [|x t IH];intros [|u us];try reflexivity.
  cbn [carryAll length]. now rewrite IH.
Qed.
Lemma changed_height g : length (prepared g)=parsedWidth g.
Proof.
  unfold prepared,parsedWidth. destruct (Nat.eqb _ _); [apply carried_length|reflexivity].
Qed.
Lemma carried_contents xs ys : map bodyOf (carryAll xs ys)=map bodyOf ys.
Proof.
  revert xs;induction ys as [|x t IH];intros [|u us];try reflexivity.
  cbn [carryAll map]. rewrite IH. unfold carry. now destruct (orb _ _).
Qed.
Lemma unchanged_role old new :
  errorRow (carry old new)=errorRow new /\
  (errorRow old=false -> errorRow new=false -> sameStructure new=true ->
   paragraph (frame (carry old new))=paragraph (frame old)).
Proof. destruct old as [x [] a],new as [y [] []];cbn;intuition discriminate. Qed.
Theorem changed_context old new :
  sameStructure new=false -> carry old new=new.
Proof. unfold carry. intros ->. now destruct (errorRow old), (errorRow new). Qed.
Print Assumptions changed_context.

Definition priorBody := flat_map wireBefore.
Definition afterBody source := flat_map (wireAfter source).
Theorem reverse_groups source gs : forall rank (prefix suffix:Text),
  applySections (schedule source rank (length prefix) gs)
    (prefix++priorBody gs++suffix)=prefix++afterBody source gs++suffix.
Proof.
  unfold priorBody,afterBody. induction gs as [|g gs IH];intros n l r;[reflexivity|].
  cbn [schedule flat_map]. rewrite <-length_app.
  rewrite <-(app_assoc (wireBefore g)),(app_assoc l (wireBefore g)).
  unfold wireAfter at 1. unfold drawn at 1.
  destruct (needsUpdate source g).
  - cbn [applySections pending offset erased added]. rewrite IH.
    unfold wireBefore. rewrite <-!app_assoc. rewrite write_exact. reflexivity.
  - rewrite IH. unfold wireBefore. now rewrite <-!app_assoc.
Qed.
Print Assumptions reverse_groups.

(* Physical ranks are sums of the ACTUAL original block counts. A
   candidate never has zero input width, including an empty paragraph. *)
Lemma prior_nonempty g : 0<priorWidth g.
Proof. apply le_n_S,le_0_n. Qed.
Lemma width_left n g : n<n+priorWidth g.
Proof.
  cbn [priorWidth oldGroup length]. rewrite <-plus_n_Sm. apply le_n_S,plus_left.
Qed.
Lemma blocks_order source gs : forall n pos,
  let groups:=map area (schedule source n pos gs) in
  grouped groups /\
  (forall u,member u groups -> n<=left u /\ right u<=n+rowsBefore gs /\ 0<afterCount u).
Proof.
  induction gs as [|g tail IH];intros n p.
  - cbn. tauto.
  - cbn [schedule rowsBefore]. rewrite StringEditor.assoc.
    destruct (IH (n+priorWidth g) (p+length (wireBefore g))) as [O L].
    assert (B:forall u,member u (map area (schedule source (n+priorWidth g)
        (p+length (wireBefore g)) tail))->
        n<=left u /\ right u<=n+priorWidth g+rowsBefore tail /\ 0<afterCount u).
    { intros u H. destruct (L u H) as [R S]. split;[exact (trans (plus_left _ _) R)|exact S]. }
    destruct (needsUpdate source g).
    + cbn [map pending area]. split.
      * split;[apply width_left|]. split;[|assumption]. intros u H. apply (proj1 (L u H)).
      * intros u [E|H];[subst u|apply B,H]. split;[constructor|].
        split;[apply plus_left|apply le_n_S,le_0_n].
    + exact (conj O B).
Qed.
Theorem indivisible_spans source gs start pos cover_ g :
  let groups:=map area (schedule source start pos gs) in
  let all:=folded cover_ groups in
  (member g (retainedGroups all groups) <-> member g groups /\ outside cover_ g=true) /\
  (member g groups -> if outside cover_ g then separateGroup all g else containsGroup all g).
Proof.
  intros groups all. pose proof (proj1 (blocks_order source gs start pos)) as G.
  split;[apply registered_exactly_once;exact G|apply closure_groups;exact G].
Qed.

Require Import Bridge.
Lemma starts_at source pre g post : forall rank pos,
  member (rank+rowsBefore pre) (map (fun j=>left (area j))
      (schedule source rank pos (pre++g::post))) <-> needsUpdate source g=true.
Proof.
  induction pre as [|b pre IH];intros n pos.
  - cbn [app rowsBefore schedule]. rewrite <-plus_n_O.
    remember (schedule source (n+priorWidth g) (pos+length (wireBefore g)) post) as more.
    assert (L:forall j,member j (map area more)->n<left j).
    { subst. intros j J. exact (trans (width_left n g)
           (proj1 (proj2 (blocks_order source post _ _) j J))). }
    assert (N:~member n (map (fun j=>left (area j)) more)).
    { clear Heqmore. induction more as [|j js M];[cbn;tauto|].
      intros [E|H].
      - pose proof (L (area j) (or_introl eq_refl)) as C. rewrite <-E in C. exact (no_cycle C).
      - exact (M (fun x X=>L x (or_intror X)) H). }
    destruct (needsUpdate source g);cbn [map member area pending left];intuition discriminate.
  - cbn [app rowsBefore schedule]. rewrite StringEditor.assoc.
    specialize (IH (n+priorWidth b) (pos+length (wireBefore b))).
    destruct (needsUpdate source b);[|exact IH].
    assert (N:n+priorWidth b+rowsBefore pre<>n).
    { intro E. pose proof (trans (width_left n b) (plus_left _ (rowsBefore pre))) as H.
      rewrite E in H. exact (no_cycle H). }
    cbn [map member area pending left]. tauto.
Qed.

Lemma extend_schedule source pre tail :
  forall n pos, schedule source n pos (pre++tail)=
  schedule source n pos pre++
  schedule source (n+rowsBefore pre) (pos+length (priorBody pre)) tail.
Proof.
  unfold priorBody. induction pre as [|c pre IH];intros n p.
  - cbn [schedule app rowsBefore flat_map length]. now rewrite <-!plus_n_O.
  - cbn [app schedule rowsBefore flat_map]. rewrite length_app,!StringEditor.assoc.
    destruct (needsUpdate source c);cbn [app];now rewrite IH.
Qed.
Lemma group_events_join jobs more :
  executeEvents (jobs++more)=executeEvents more++executeEvents jobs.
Proof.
  induction jobs as [|j jobs IH].
  - cbn [app executeEvents]. induction (executeEvents more);cbn;congruence.
  - cbn [app executeEvents]. now rewrite IH,app_assoc.
Qed.
Print Assumptions indivisible_spans.
Print Assumptions starts_at.

(* Shift signed differences without ever truncating an intermediate
   negative value to a natural. Both sums are over the same prefix. *)
Lemma plus_swap a b c d : (a+b)+(c+d)=(a+c)+(b+d).
Proof.
  rewrite <-!StringEditor.assoc. rewrite (StringEditor.assoc b c), (StringEditor.comm b c).
  now rewrite <-StringEditor.assoc.
Qed.
Lemma after_balance source gs def :
  forall n p, n+rowsBefore gs<=def ->
  let js:=schedule source n p gs in
  rowsBefore gs+addedBefore def js=rowsAfter source gs+removedBefore def js.
Proof.
  induction gs as [|g gs IH];intros n p bound;[reflexivity|].
  cbn [rowsBefore] in bound. rewrite StringEditor.assoc in bound.
  specialize (IH (n+priorWidth g) (p+length (wireBefore g)) bound).
  assert (here:Nat.ltb n def=true).
  { apply le_bool. exact (trans (width_left n g) (trans (plus_left _ _) bound)). }
  cbn [schedule rowsBefore rowsAfter]. unfold drawn at 1.
  destruct (needsUpdate source g) eqn:A.
  - cbn [pending area left addedBefore removedBefore beforeCount afterCount].
    rewrite here,changed_height,plus_swap,IH,(plus_swap (parsedWidth g)).
    now rewrite (StringEditor.comm (parsedWidth g)).
  - cbn zeta in IH. rewrite <-!StringEditor.assoc,IH. reflexivity.
Qed.
Lemma later_ignored source gs def : forall n p, def<=n ->
  let js:=schedule source n p gs in
  addedBefore def js=0 /\ removedBefore def js=0.
Proof.
  induction gs as [|g gs IH];intros n p N;[now split|].
  specialize (IH (n+priorWidth g) (p+length (wireBefore g)) (trans N (plus_left _ _))).
  cbn [schedule]. destruct (needsUpdate source g);[|exact IH].
  cbn [pending area left addedBefore removedBefore].
  assert (F:Nat.ltb n def=false).
  { destruct (Nat.ltb n def) eqn:E;[|reflexivity]. exfalso.
    apply le_bool in E. exact (no_cycle (trans E N)). }
  now rewrite F.
Qed.
Lemma only_prefix def start rest :
  addedBefore def rest=0 -> removedBefore def rest=0 ->
  addedBefore def (start++rest)=addedBefore def start /\
  removedBefore def (start++rest)=removedBefore def start.
Proof.
  intros A B. induction start as [|j tail [L R]];[now split|].
  cbn [app addedBefore removedBefore]. now rewrite L,R.
Qed.
Theorem definition_position source prefix suffix :
  let old:=rowsBefore prefix in
  let js:=schedule source 0 0 (prefix++suffix) in
  adjusted old js=rowsAfter source prefix.
Proof.
  cbn zeta. unfold adjusted. rewrite extend_schedule.
  destruct (@later_ignored source suffix _ _ (0+length (priorBody prefix))
          (le_n (rowsBefore prefix))) as [A B].
  destruct (only_prefix _ (schedule source 0 0 prefix) _ A B) as [L R].
  change (0+rowsBefore prefix) with (rowsBefore prefix).
  rewrite L,R,(@after_balance source prefix _ 0 0 (le_n (rowsBefore prefix))).
  now rewrite StringEditor.comm,sub_plus.
Qed.
Print Assumptions definition_position.

Theorem update_order source standard edge def declared prior replace location size pre g post :
  let all:=schedule source 0 0 (pre++g::post) in
  let n:=rowsBefore pre in let p:=length (priorBody pre) in
  let previous:=schedule source 0 0 pre in
  let later:=schedule source (n+priorWidth g) (p+length (wireBefore g)) post in
  let own:=if needsUpdate source g then groupEvents (pending n p g) else [] in
  let count:=declared+leftWidth edge+rightWidth edge in
  let cover:=foldRange (def-leftWidth edge) count prior replace all in
  groupTrace standard edge source def declared prior replace all location size=
  Fold (lo cover) (hi cover-lo cover) (replacementSize count cover)::
  Dependents (map left (retainedGroups cover (map area all)))::
  executeEvents later++own++executeEvents previous++
    phaseEnd source standard edge location size.
Proof.
  intros all n p previous later own count cover.
  unfold groupTrace,phaseEnd. fold count cover.
  assert (E:executeEvents all=executeEvents later++own++executeEvents previous).
  { unfold all,previous,later,own,n,p. rewrite extend_schedule,group_events_join.
    cbn [schedule Nat.add]. destruct (needsUpdate source g);cbn [executeEvents app].
    - now rewrite <-app_assoc.
    - reflexivity. }
  rewrite E. now rewrite <-!app_assoc.
Qed.
Print Assumptions update_order.
