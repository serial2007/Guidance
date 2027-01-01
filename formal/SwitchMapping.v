(* Two snapshots, two coordinates. A navigation lane can never be
   passed to a source writer. No uniqueness of visible strings or
   optimality of a suggested text diff is required. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor Rank Balance Restriction
 Damage Selection Reload Pieces IndexedRows ColumnProgram SwitchMappingProgram.

Lemma bound_spec p n : bound p n<=n /\ (p<=n -> bound p n=p).
Proof.
 unfold bound. destruct (Nat.ltb p n) eqn:E.
 - apply le_bool in E. split;[exact (le_S_n _ _ (le_S _ _ E))|auto].
 - apply less_true,le_bool in E. split;[apply le_n|intro L;now apply both_way].
Qed.
Lemma bound_mono p q n : p<=q -> bound p n<=bound q n.
Proof.
 intro L. destruct (Nat.ltb q n) eqn:E.
 - apply le_bool in E. pose proof (le_S_n _ _ (le_S _ _ E)) as B.
   rewrite (proj2 (bound_spec q n) B),(proj2 (bound_spec p n) (trans L B)). exact L.
 - change (bound p n <= if Nat.ltb q n then q else n).
   rewrite E. apply bound_spec.
Qed.
Theorem current_pair r b s br sr :
 returning r b s br sr=true <-> r=true /\ b=true /\ s=true /\ br=true /\ sr=true.
Proof.
 unfold returning;split.
 - intro H. repeat match goal with
   | X:andb _ _=true |- _=>apply andb_iff in X as [? ?] end. auto 6.
 - intros [-> [-> [-> [-> ->]]]]. reflexivity.
Qed.
Theorem inverse_edge current at_ track pan y :
 reuseEdge current at_ track pan y=true <->
 current=true /\ at_=true /\ track=true /\ pan=true /\ y=true.
Proof. apply current_pair. Qed.
Theorem no_stale_lookup a b ready same body source :
 snapshot a b ready same body source=true ->
 a=false /\ b=false /\ ready=true /\ same=true /\ body=true /\ source=true.
Proof.
 unfold snapshot. intro H. repeat match goal with
 | X:andb _ _=true |- _=>apply andb_iff in X as [? ?] end.
 destruct a,b;try discriminate;auto 7.
Qed.
Theorem origin top left : atOrigin top left=true <-> top=true /\ left=true.
Proof. apply andb_iff. Qed.

(* Serialized empty separators are right aligned at the next occupied
   rank. Clamping can lose an offset only when a gap is narrower. *)
Lemma sub_bound a b : a-b<=a.
Proof. revert a. induction b;intros [|a];cbn;auto using le_S,le_n. Qed.
Lemma decrease a b s : a<=b -> s-b<=s-a.
Proof.
 revert b s. induction a;intros [|b] [|s] H;try solve [inversion H|apply le_n].
 - change (S s-S b<=S s). apply sub_bound.
 - exact (IHa b s (le_S_n _ _ H)).
Qed.
Theorem gap_bound stop width k : width<=stop ->
 stop-width<=blank stop width k /\ blank stop width k<=stop /\
 (k<=width -> blank stop width k=stop-k).
Proof.
 intro H. unfold blank. pose proof (proj1 (bound_spec k width)) as L.
 rewrite (proj1 (le_bool _ _) (trans L H)). split.
 - now apply decrease.
 - split.
   + apply sub_bound.
   + intro E. now rewrite (proj2 (bound_spec k width) E).
Qed.
Theorem gap_round_trip stop width stop' width' k :
 width<=stop -> width'<=stop' -> k<=width -> k<=width' ->
 blank stop' width' (stop-blank stop width k)=stop'-k.
Proof.
 intros L R A B. rewrite (proj2 (proj2 (gap_bound stop width k L)) A).
 pose proof (split_order _ _ (proj1 (le_bool _ _) (trans A L))) as E.
 assert (D:stop-(stop-k)=k).
 { rewrite (comm k (stop-k)) in E.
   pose proof (sub_plus (stop-k) k) as P. now rewrite E in P. }
 rewrite D. exact (proj2 (proj2 (gap_bound stop' width' k R)) B).
Qed.

Lemma contains_exact a b p : contains a b p=true <-> a<=p /\ p<=b.
Proof.
 unfold contains. split.
 - intro H. apply andb_iff in H as [A B]. split;now apply le_bool.
 - intros [A B]. apply andb_iff;split;now apply le_bool.
Qed.
Fixpoint prior raw p ls := match ls with
 | nil=>True | h::t=>last raw h<p /\ prior raw p t end.
Theorem owner_rank raw p prefix h suffix :
 prior raw p prefix ->
 first raw h<=p -> p<=last raw h ->
 lookup raw p (prefix++h::suffix)=Some h.
Proof.
 induction prefix as [|a t IH];intros L F E;cbn [app lookup].
 - rewrite (less_false _ _ (proj1 (le_bool _ _) E)),(proj2 (contains_exact _ _ _) (conj F E)). reflexivity.
 - destruct L as [A L]. unfold Nat.ltb. rewrite (proj1 (le_bool _ _) A). now apply IH.
Qed.
Theorem both_directions prefix h suffix raw body :
 prior true raw prefix -> prior false body prefix ->
 rawStart h<=raw -> raw<=rawEnd h -> bodyStart h<=body -> body<=bodyEnd h ->
 lookup true raw (prefix++h::suffix)=Some h /\ lookup false body (prefix++h::suffix)=Some h.
Proof. intros. split;now apply owner_rank. Qed.
Theorem no_gap raw p ls h : lookup raw p ls=Some h ->
 first raw h<=p /\ p<=last raw h.
Proof.
 induction ls as [|u ls IH];[discriminate|]. cbn [lookup].
 destruct (Nat.ltb _ _);[exact IH|]. destruct (contains _ _ _) eqn:E;[|discriminate].
 intro H;injection H as H. subst u. now apply contains_exact.
Qed.

(* Ordered edit islands are validated by the two-frontier verifier
   already shared with the actual source writer. No matching size,
   edit minimality or evidence about distinct substrings is assumed. *)
Lemma delta_bounds x y a b n k u v :
 acceptsDelta x y a b n k u v=true ->
 x<=a /\ y<=b /\ a+n<=u /\ b+k<=v /\ a-x=b-y.
Proof.
 unfold acceptsDelta. intro H.
 apply andb_iff in H as [L R]. apply andb_iff in L as [A B].
 apply andb_iff in R as [U E]. apply andb_iff in U as [O N].
 apply le_bool in A,B,O,N. apply eqb_true in E. auto 6.
Qed.
Lemma kept_limit x y a b p : y<=b -> a-x=b-y -> p<=a ->
 y+(p-x)<=b.
Proof.
 intros Y E L. pose proof (proj2 (le_bool _ _) (sub_le _ _ x (proj1 (le_bool _ _) L))) as P.
 rewrite E in P. pose proof (plus_both (le_n y) P) as Q.
 now rewrite (split_order _ _ (proj1 (le_bool _ _) Y)) in Q.
Qed.
Lemma not_after p r : Nat.ltb p r=true -> p<=r.
Proof. intro H. apply le_bool in H. exact (le_S_n _ _ (le_S _ _ H)). Qed.
Theorem walk_inside old new ds : forall x y groups p,
 x<=length old -> y<=length new -> verify old new ds x y=Some groups ->
 x<=p -> p<=length old -> y<=walk ds x y p /\ walk ds x y p<=length new.
Proof.
 induction ds as [|[[[[a b] n] k]|] ds IH];intros x y groups p X Y;[| |discriminate].
 - cbn [verify walk]. destruct (sameText _ _) as [T|];[|discriminate].
   intros _ _ P. split;[apply plus_left|].
   pose proof (f_equal (@length nat) T) as Eq.
   rewrite (consumed old x (proj1 (le_bool _ _) X)),
           (consumed new y (proj1 (le_bool _ _) Y)) in Eq.
   exact (kept_limit _ _ _ _ _ Y Eq P).
 - cbn [verify walk]. destruct (acceptsDelta _ _ _ _ _ _ _ _) eqn:D;[|discriminate].
   destruct (sameText _ _);[|discriminate].
   destruct (verify _ _ _ _ _) as [more|] eqn:T;[|discriminate].
   intros _ L P. destruct (delta_bounds _ _ _ _ _ _ _ _ D) as [A [B [O [N E]]]].
   destruct (Nat.ltb p a) eqn:Q.
   + split;[apply plus_left|].
     exact (trans (kept_limit _ _ _ _ _ B E (not_after _ _ Q)) (trans (plus_left _ k) N)).
   + destruct (Nat.ltb p (a+n)) eqn:R.
     * split;[exact (trans B (plus_left _ _))|].
       exact (trans (plus_both (le_n b) (proj1 (bound_spec (p-a) k))) N).
     * apply less_true,le_bool in R.
       destruct (IH _ _ _ _ O N T R P) as [F G]. split;[|exact G].
       exact (trans B (trans (plus_left _ _) F)).
Qed.
Lemma monotone_minus p q n : p<=q -> p-n<=q-n.
Proof. intro H. apply le_bool,sub_le,le_bool. exact H. Qed.
Theorem walk_order old new ds : forall x y groups p q,
 x<=length old -> y<=length new -> verify old new ds x y=Some groups ->
 x<=p -> p<=q -> q<=length old -> walk ds x y p<=walk ds x y q.
Proof.
 induction ds as [|[[[[a b] n] k]|] ds IH];intros x y groups p q X Y;[| |discriminate].
 - cbn [walk]. intros _ _ L _. apply plus_both;[apply le_n|now apply monotone_minus].
 - cbn [verify walk]. destruct (acceptsDelta _ _ _ _ _ _ _ _) eqn:D;[|discriminate].
   destruct (sameText _ _);[|discriminate].
   destruct (verify _ _ _ _ _) as [more|] eqn:T;[|discriminate].
   intros _ L P Q. destruct (delta_bounds _ _ _ _ _ _ _ _ D) as [A [B [O [N E]]]].
   destruct (Nat.ltb q a) eqn:qa.
   + apply le_bool in qa. unfold Nat.ltb. rewrite (proj1 (le_bool _ _) (trans (le_n_S _ _ P) qa)).
     exact (plus_both (le_n y) (monotone_minus _ _ _ P)).
   + destruct (Nat.ltb q (a+n)) eqn:qt.
     * destruct (Nat.ltb p a) eqn:pa.
       -- exact (trans (kept_limit _ _ _ _ _ B E (not_after _ _ pa)) (plus_left _ _)).
       -- apply le_bool in qt. unfold Nat.ltb. rewrite (proj1 (le_bool _ _) (trans (le_n_S _ _ P) qt)).
          exact (plus_both (le_n b) (bound_mono _ _ k (monotone_minus _ _ _ P))).
     * apply less_true,le_bool in qt.
       pose proof (proj1 (walk_inside old new ds _ _ _ _ O N T qt Q)) as W.
       destruct (Nat.ltb p a) eqn:pa.
       -- exact (trans (kept_limit _ _ _ _ _ B E (not_after _ _ pa)) (trans (plus_left _ k) W)).
       -- destruct (Nat.ltb p (a+n)) eqn:pt.
          ++ exact (trans (plus_both (le_n b) (proj1 (bound_spec _ k))) W).
          ++ apply less_true,le_bool in pt. exact (IH _ _ _ _ _ O N T pt P Q).
Qed.

Theorem verified_project old new ds p target :
 p<=length old -> project old new ds p=Some target -> target<=length new.
Proof.
 intros P. unfold project. destruct (sameText old new) as [->|].
 - intro H;injection H as H;now subst.
 - destruct (verify _ _ _ _ _) as [bands|] eqn:E;[|discriminate].
   intro H;injection H as H;subst target.
   exact (proj2 (walk_inside old new ds 0 0 bands p (le_0_n _) (le_0_n _) E (le_0_n _) P)).
Qed.
Theorem project_order old new ds p q a b :
 p<=q -> q<=length old ->
 project old new ds p=Some a -> project old new ds q=Some b -> a<=b.
Proof.
 intros P Q. unfold project. destruct (sameText old new) as [->|].
 - intros H J;injection H as H;injection J as J;now subst.
 - destruct (verify _ _ _ _ _) as [bands|] eqn:E;[|discriminate].
   intros H J;injection H as H;injection J as J;subst a b.
   exact (walk_order old new ds 0 0 bands p q (le_0_n _) (le_0_n _) E (le_0_n _) P Q).
Qed.

Lemma offset_limit markers p : offset markers p<=length markers.
Proof.
 induction markers as [|h t IH];[apply le_n|]. cbn [offset length].
 destruct (Nat.ltb _ _);[now apply le_n_S|apply le_0_n].
Qed.
Theorem bounded_column raw p stop markers plain rich ds target :
 length markers=length plain -> p<=(if raw:bool then stop else length rich) ->
 column raw p stop markers plain rich ds=Some target ->
 target<=(if raw then length rich else stop).
Proof.
 intros L B. destruct raw;cbn [column].
 - apply verified_project. rewrite <-L. apply offset_limit.
 - destruct (project _ _ _ _) as [q|];[|discriminate].
   destruct (Nat.leb _ _) eqn:E;[|discriminate]. intro H. injection H as H. subst.
   now apply le_bool.
Qed.

(* Exact column round-trip for unambiguous anchors. Multiple units
   of a decoded entity share a source anchor and return to its first
   visible unit; the saved inverse keeps the original finer position. *)
Fixpoint below p markers :=
 match markers with []=>True | h::t=>h<p /\ below p t end.
Lemma offset_at l p t : below p l ->
 offset (l++p::t) p=length l.
Proof.
 induction l as [|h t' IH];intro H;cbn [app offset length].
 - now rewrite never_self.
 - destruct H as [P B]. unfold Nat.ltb. rewrite (proj1 (le_bool _ _) P). now rewrite IH by assumption.
Qed.
Lemma source_at l p t stop :
 sourceAt (l++p::t) (length l) stop=p.
Proof. induction l;auto. Qed.
Theorem column_round_trip l p t stop same ds1 ds2 :
 below p l -> p<=stop ->
 column false (length l) stop (l++p::t) same same ds1=Some p /\
 column true p stop (l++p::t) same same ds2=Some (length l).
Proof.
 intros B P. unfold column,project. destruct (sameText same same);[|contradiction].
 rewrite source_at,(offset_at l p t B),(proj1 (le_bool _ _) P). now split.
Qed.

(* Sorting is done once, after independent projection of the anchor
   and focus. The two mapped endpoints always form the final range,
   even if a fallback guessed them in the opposite order. *)
Theorem endpoints a p x y :
 (ordered a p x y=(x,y) \/ ordered a p x y=(y,x)) /\
 (a<p -> fst (ordered a p x y)<=snd (ordered a p x y)) /\
 (p<a -> snd (ordered a p x y)<=fst (ordered a p x y)).
Proof.
 split;[unfold ordered;destruct (flipped _ _ _ _);auto|].
 split;intro L;unfold ordered,flipped.
 -
   assert (K:a<=p) by exact (le_S_n _ _ (le_S _ _ L)).
   rewrite (less_false _ _ (proj1 (le_bool _ _) K)).
   assert (F:Nat.ltb a p=true) by now apply le_bool. rewrite F.
   destruct (Nat.ltb y x) eqn:T;[exact (not_after _ _ T)|now apply less_true,le_bool in T].
 - assert (K:p<=a) by exact (le_S_n _ _ (le_S _ _ L)).
   rewrite (less_false _ _ (proj1 (le_bool _ _) K)).
   assert (F:Nat.ltb p a=true) by now apply le_bool. rewrite F.
   destruct (Nat.ltb x y) eqn:T;[exact (not_after _ _ T)|now apply less_true,le_bool in T].
Qed.
Print Assumptions current_pair.
Print Assumptions inverse_edge.
Print Assumptions gap_round_trip.
Print Assumptions both_directions.
Print Assumptions project_order.
Print Assumptions bounded_column.
Print Assumptions column_round_trip.
Print Assumptions endpoints.

Lemma normalized_length plain : forall rich,length (normalized plain rich)=length plain.
Proof.
 induction plain as [|u t IH];intros [|h r];try reflexivity;
 cbn [length normalized];f_equal;apply IH.
Qed.
Theorem soft_break prefix suffix a b :
 length prefix=length a ->
 normalized (prefix++10::suffix) (a++b)=
 normalized prefix a++normalized (10::suffix) b.
Proof.
 revert a. induction prefix as [|u t IH];intros [|x xs] E;try discriminate;[reflexivity|].
 cbn [normalized app]. f_equal. injection E as E. exact (IH xs E).
Qed.
Theorem local_bounded raw p stop markers plain rich ds target :
 length markers=length plain -> p<=(if raw:bool then stop else length rich) ->
 local raw p stop markers plain rich ds=Some target ->
 target<=(if raw then length rich else stop).
Proof.
 intro N. unfold local. apply bounded_column. now rewrite normalized_length.
Qed.
Theorem no_stale_draft fallback last :
 choose None true fallback last=None.
Proof. reflexivity. Qed.
Theorem prefer_occurrence n last fallback projected :
 n<=last -> choose (Some n) projected fallback last=Some n.
Proof.
 intro H. unfold choose. now rewrite (proj2 (bound_spec n last) H).
Qed.

Lemma cap_point side p last item :
 point side p last item<=last.
Proof.
 destruct item;[apply bound_spec|destruct side;[apply le_0_n|apply bound_spec]].
Qed.
Theorem installed a p last left right :
 let result:=orderedRange a p last left right in
 fst result<=last /\ snd result<=last /\
 (a<p -> fst result<=snd result) /\
 (p<a -> snd result<=fst result).
Proof.
 unfold orderedRange. set (f:=point true p last right).
 set (b:=point false f last left).
 destruct (endpoints a p b f) as [Choice D].
 cbn zeta. assert (X:b<=last) by apply cap_point.
 assert (Y:f<=last) by apply cap_point.
 split;[destruct Choice as [->| ->];assumption|].
 split;[destruct Choice as [->| ->];assumption|exact D].
Qed.
Theorem exact_inverse a p oldA oldP last :
 oldA<=last -> oldP<=last ->
 (a<p -> oldA<=oldP) -> (p<a -> oldP<=oldA) ->
 orderedRange a p last (Some oldA) (Some oldP)=(oldA,oldP).
Proof.
 intros A P U V. unfold orderedRange,point.
 rewrite (proj2 (bound_spec oldA last) A),(proj2 (bound_spec oldP last) P).
 unfold ordered,flipped.
 destruct (Nat.ltb a p) eqn:L.
 - apply le_bool in L.
   pose proof (le_S_n _ _ (le_S _ _ L)) as D.
   rewrite (less_false _ _ (proj1 (le_bool _ _) D)),(less_false _ _ (proj1 (le_bool _ _) (U L))).
   reflexivity.
 - destruct (Nat.ltb p a) eqn:R;[|reflexivity]. apply le_bool in R.
   rewrite (less_false _ _ (proj1 (le_bool _ _) (V R))). reflexivity.
Qed.
Theorem independent_edge first saved mapped prior a b live same track sameX sameY home left :
 first<>saved ->
 reading live same track sameX sameY home left saved first a mapped prior=
 reading live same track sameX sameY home left saved first b mapped prior.
Proof.
 intro N. unfold reading.
 destruct (Nat.eqb first saved) eqn:E;[exfalso;now apply N,eqb_true|reflexivity].
Qed.
Print Assumptions local_bounded.
Print Assumptions installed.
Print Assumptions exact_inverse.
Print Assumptions independent_edge.

(* End-to-end local transfer. A successfully mapped position must lie in
   the very same bound occurrence on the other side, in either direction. *)
Theorem same_lane raw rows pos markers plain rich ds target :
 mappedLane raw rows pos markers plain rich ds=Some target ->
 exists r,lookup raw pos rows=Some r /\
   first raw r<=pos /\ pos<=last raw r /\
   first (negb raw) r<=target /\ target<=last (negb raw) r.
Proof.
 unfold mappedLane.
 destruct (lookup _ _ _) as [r|] eqn:R;[|discriminate].
 destruct (andb _ _) eqn:D;[|discriminate].
 apply andb_iff in D as [F D]. apply andb_iff in D as [V L]. apply eqb_true in V,L.
 destruct (local _ _ _ _ _ _ _) as [k|] eqn:E;[|discriminate].
 intro H. injection H as H. subst target.
 destruct (no_gap _ _ _ _ R) as [P Q].
 exists r. split;[reflexivity|]. split;[exact P|]. split;[exact Q|]. split;[apply plus_left|].
   assert (K:k<=last (negb raw) r-first (negb raw) r).
   { pose proof (local_bounded raw (pos-first raw r) (rawEnd r-rawStart r) markers plain rich ds k V) as G.
     destruct raw;cbn [first last negb] in *.
     - rewrite <-L. apply G;[now apply monotone_minus|exact E].
     - apply G;[rewrite L;now apply monotone_minus|exact E]. }
   pose proof (plus_both (le_n (first (negb raw) r)) K) as U.
   now rewrite (split_order _ _ F) in U.
Qed.
Theorem matched_before_guess l fallback projected last :
 l<=last ->
 choose (resolve None None (Some l) None None) projected fallback last=Some l.
Proof. apply prefer_occurrence. Qed.
Theorem horizontal_limit live visible width column margin maximum p :
 pan live visible width column margin maximum=Some p ->
 live=true /\ visible=true /\ p<=maximum /\
 (column<width -> p=0).
Proof.
 unfold pan. destruct (andb live visible) eqn:E;[|discriminate].
 intro H. injection H as H. subst p. apply andb_iff in E as [A B].
 split;[exact A|]. split;[exact B|]. split;[apply bound_spec|].
 intro L. assert (P:Nat.ltb column width=true) by now apply le_bool.
 rewrite P. apply bound_spec,le_0_n.
Qed.
Print Assumptions same_lane.
Print Assumptions matched_before_guess.
Print Assumptions horizontal_limit.

(* The lexical map may contain physical LF even when Qt keeps both
   lines in one paragraph. A translated break consumes exactly one
   column, including the final break before a structural marker. *)
Definition matching plain rich :=
 translated (Nat.eqb rich plain) (Nat.eqb plain 10)
            (orb (Nat.eqb rich 32) (Nat.eqb rich 8232)).
Lemma translated_exact plain rich :
 matching plain rich=true -> softUnit plain (Some rich)=rich.
Proof.
 unfold matching,translated,softUnit.
 destruct (Nat.eqb rich plain) eqn:M.
 - apply eqb_true in M. subst rich.
   destruct (Nat.eqb plain 10) eqn:Q;[now apply eqb_true in Q;subst|auto].
 - destruct (Nat.eqb plain 10) eqn:Q;[|discriminate].
   destruct (Nat.eqb rich 32) eqn:T;[apply eqb_true in T;now subst|].
   intro H. change (Nat.eqb rich 8232=true) in H. apply eqb_true in H. now subst.
Qed.
Fixpoint alignedUnits (plain rich:Text) :=
 match plain,rich with
 | [],[]=>True
 | a::t,b::u=>matching a b=true /\ alignedUnits t u
 | _,_=>False
 end.
Lemma normalized_exact plain rich :
 alignedUnits plain rich -> normalized plain rich=rich.
Proof.
 revert rich. induction plain as [|a t IH];intros [|b u] H;
 try solve [contradiction|reflexivity].
 destruct H as [M H]. cbn [normalized]. now rewrite (translated_exact _ _ M),(IH u H).
Qed.
Theorem translated_round_trip plain rich l p t stop ds1 ds2 :
 alignedUnits plain rich -> below p l -> p<=stop ->
 local false (length l) stop (l++p::t) plain rich ds1=Some p /\
 local true p stop (l++p::t) plain rich ds2=Some (length l).
Proof.
 intro H. unfold local. rewrite (normalized_exact _ _ H). apply column_round_trip.
Qed.
Print Assumptions translated_round_trip.

(* A successful forward selection followed by an unchanged inverse
   restores both original endpoints, including a range that collapsed
   into one object or one hidden structural marker. *)
Theorem unchanged_return a p oldLast last left right :
 a<=oldLast -> p<=oldLast ->
 let result:=orderedRange a p last left right in
 orderedRange (fst result) (snd result) oldLast (Some a) (Some p)=(a,p).
Proof.
 intros A P. cbn zeta.
 destruct (installed a p last left right) as [_ [_ [F B]]].
 apply exact_inverse;[exact A|exact P| |].
 - intro U. destruct (Nat.ltb p a) eqn:L;[|now apply less_true,le_bool in L].
   apply le_bool in L. apply le_bool in U.
   pose proof (less_false _ _ (proj1 (le_bool _ _) (B L))) as E. unfold Nat.ltb in E. rewrite E in U. discriminate.
 - intro U. destruct (Nat.ltb a p) eqn:L;[|now apply less_true,le_bool in L].
   apply le_bool in L. apply le_bool in U.
   pose proof (less_false _ _ (proj1 (le_bool _ _) (F L))) as E. unfold Nat.ltb in E. rewrite E in U. discriminate.
Qed.
Print Assumptions unchanged_return.
