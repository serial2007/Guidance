(* Each slice is already projected by Logical::Selection. In particular
   a rectangular selection may have disjoint rows. Neither a line's
   height nor the distance to the next accepted slice enters the cut. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender StringEditor Rank FenceLookup Balance RefHistory
 ScriptFaceProgram ScriptFace InkRangeProgram CellSpellingProgram CellSpelling.
Set Implicit Arguments.

Definition covers point window :=
 match window with Some (a,z)=>a<=point /\ point<z | None=>False end.
Theorem visited_iff lo hi base size allowed point :
 covers point (inkVisit lo hi base size allowed) <->
 allowed=true /\ lo<=point /\ point<hi /\ base<=point /\ point<base+size.
Proof.
 unfold inkVisit,beginInk,endInk. destruct allowed;[|cbn;intuition discriminate].
 destruct (Nat.ltb (Nat.max lo base) (Nat.min hi (base+size))) eqn:E.
 - cbn [covers]. split.
   + intros [A B]. repeat split; eauto using trans,max_l,max_r,minL,minR.
   + intros [_ [A [B [C D]]]]. split;[now apply max_up|now apply lowerMin].
 - split;[contradiction|]. intros [_ [A [B [C D]]]].
   assert (L:Nat.max lo base<Nat.min hi (base+size)).
   { eapply trans;[apply le_n_S,max_up;[exact A|exact C]|now apply lowerMin]. }
   apply le_bool in L. unfold Nat.ltb in E. congruence.
Qed.

(* Compare the independent serialization clip with the format visitor
   on the same accepted fragment. Payload includes object properties. *)
Definition selectedAtoms a z p (x:CellSpellingProgram.Fragment) :=
 match inkVisit a z p (length (snd x)) true with
 | None=>[]
 | Some (start,stop)=>map (tag (fst x))
    (firstn (stop-start) (skipn (start-p) (snd x)))
 end.
Fixpoint selected a z p runs :=
 match runs with []=>[] | x::xs=>
 selectedAtoms a z p x++selected a z (p+length (snd x)) xs end.
Theorem identical_slice a z p runs :
 selected a z p runs=interval (a-p) (z-p) (all runs).
Proof.
 rewrite <-exact_fragments. revert p.
 induction runs as [|x xs IH];intro p;[reflexivity|].
 cbn [selected emitRange]. rewrite IH. unfold selectedAtoms,inkVisit,beginInk,endInk,clip.
 now destruct (Nat.ltb _ _).
Qed.

Definition bounded lo hi (change:FormatChange) :=
 lo<=atFrom change /\ atFrom change<atTo change /\ atTo change<=hi.
Fixpoint within lo hi changes :=
 match changes with []=>True | x::xs=>bounded lo hi x /\ within lo hi xs end.
Lemma widen lo hi a z old source changes :
 lo<=a -> z<=hi -> inside a z old source changes -> within lo hi changes.
Proof.
 revert a. induction changes as [|x xs IH];intros a L R H;[exact I|].
 destruct H as [A [B [C [_ [_ H]]]]]. split.
 - unfold bounded. repeat split;eauto using trans.
 - apply (IH (atTo x));[|assumption|assumption].
   eapply trans;[exact L|]. eapply trans;[exact A|]. apply le_S_n,le_S,B.
Qed.
Theorem submitted_interval d lo hi base size allowed frag face :
 let changes:=inkChanges d lo hi base size allowed frag face in
 within lo hi changes /\ within base (base+size) changes.
Proof.
 unfold inkChanges,inkVisit,beginInk,endInk.
 destruct allowed;[|now split]. destruct (Nat.ltb _ _);[|now split].
 destruct (formatEqual _ _);[now split|].
 split; eapply widen;try apply format_range;auto using max_l,max_r,minL,minR.
Qed.

(* Distinct slices stay distinct even when issued in a single edit
   block. A point touched by a character command has a witness in a
   particular eligible fragment, not merely in their convex hull. *)
Record Request := request {
 low:nat; high:nat; base:nat; size:nat; accepts:bool;
 currentFragment:ScriptFaceProgram.Fragment; nextFace:CharFormat }.
Definition batch d r :=
 inkChanges d (low r) (high r) (base r) (size r) (accepts r) (currentFragment r) (nextFace r).
Definition touched p (x:FormatChange) := atFrom x<=p /\ p<atTo x.
Lemma in_bounds a z changes p x :
 within a z changes -> RefHistory.member x changes -> touched p x -> a<=p /\ p<z.
Proof.
 induction changes as [|y ys IH];intros W M T;[contradiction|].
 destruct W as [[L [_ R]] W]. destruct M as [E|M];[subst y|now apply IH].
 destruct T as [A B]. split;eauto using trans.
Qed.
Lemma origin d rs p x :
 RefHistory.member x (flat_map (batch d) rs) -> touched p x ->
 exists r,RefHistory.member r rs /\ accepts r=true /\
 low r<=p /\ p<high r /\ base r<=p /\ p<base r+size r.
Proof.
 induction rs as [|r rs IH];intros M T;[contradiction|].
 cbn [flat_map] in M.
 assert (L:forall l rest:list FormatChange,RefHistory.member x (l++rest) ->
    RefHistory.member x l \/ RefHistory.member x rest).
 { induction l;intros rest E;[now right|]. destruct E as [E|E];[left;now left|].
   destruct (IHl rest E);[left;now right|now right]. }
 destruct (L _ _ M) as [A|A].
 - exists r. split;[now left|].
   assert (G:accepts r=true).
   { unfold batch,inkChanges,inkVisit in A. destruct (accepts r);[reflexivity|contradiction]. }
   destruct (submitted_interval d (low r) (high r) (base r) (size r) (accepts r)
              (currentFragment r) (nextFace r)) as [F B].
   destruct (@in_bounds _ _ _ p x F A T) as [U V].
   split;[exact G|]. split;[exact U|]. split;[exact V|].
   exact (@in_bounds _ _ _ p x B A T).
 - destruct (IH A T) as [q [Q K]]. exists q. split;[now right|exact K].
Qed.

Theorem dispatched_ranges d rs markers :
 let changes:=flat_map (batch d) rs in
 decodeBatch (applyFormats (map asRaw changes) markers)=Some (map asRaw changes,markers) /\
 forall p x,RefHistory.member x changes -> touched p x ->
 exists r,RefHistory.member r rs /\
 covers p (inkVisit (low r) (high r) (base r) (size r) (accepts r)).
Proof.
 split;[apply dispatch_exact|]. intros p x M T.
 destruct (@origin d rs p x M T) as [r [R H]]. exists r.
 split;[exact R|]. now apply visited_iff.
Qed.
Print Assumptions identical_slice.
Print Assumptions dispatched_ranges.
