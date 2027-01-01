(* A directed cursor belongs to the stored version. Never project a
   notification width into a selection. Both endpoints are independent
   of the order in which individual fragment intervals are replayed. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Selection Restriction Damage FragmentState FragmentReplay AuthoringProgram StopReplay
 Pieces CellCutsProgram SeriesProgram RefHistoryProgram SparseReplay.
Require TraceHistory WholeReplay SwitchMappingProgram SwitchMapping RuleHistory.

Definition lastUnit bs:=length (tape bs)-1.
Definition valid bs (p:Point):=fst p<=lastUnit bs /\ snd p<=lastUnit bs.
Definition restorePoint bs (p:Point):Point:=
 (Nat.min (fst p) (lastUnit bs),Nat.min (snd p) (lastUnit bs)).
Theorem placed bs p: valid bs p -> restorePoint bs p=p.
Proof.
 destruct p as [a z]. intros [A Z]. unfold restorePoint.
 rewrite (RuleHistory.min_exact _ _ A),(RuleHistory.min_exact _ _ Z). reflexivity.
Qed.
Theorem observed prior combined first n cursor pos extent :
 capture (Some prior) true combined first n cursor pos extent=prior /\
 capture None false combined first n cursor pos extent=(pos,pos) /\
 capture None true true first n cursor pos extent=cursor.
Proof. repeat split. Qed.
Theorem ordinary first width p pos extent :
 pos<=first -> first+width<=pos+extent ->
 capture None true false first width p pos extent=p.
Proof.
 intros A B. unfold capture. rewrite (proj1 (le_bool _ _) A),(proj1 (le_bool _ _) B). reflexivity.
Qed.
Theorem command_boundary requested old serial :
 overridePoint true serial serial requested old=old /\
 overridePoint true serial (S serial) requested old=requested.
Proof.
 unfold overridePoint. rewrite self_equal. split;[reflexivity|].
 assert (N:Nat.eqb serial (S serial)=false) by (induction serial;auto).
 now rewrite N.
Qed.
Theorem local_history pre h t live rest post a p x y pair root owner current index src dst :
 let old:=pre++h::t++post in let now:=pre++live::rest++post in
 valid old (a,p) -> valid now (x,y) ->
 let v:=shown now (requireSide pair) current index x y in
 let target:=endpoint pre h t rest a p pair root owner in
 let back:=endpoint pre live rest t x y (invertStops pair) current index in
 step v (target::src) dst=Some (shown old (restoreSide pair) root owner a p,src,back::dst) /\
 undoThenRedo v (target::src) dst=Some (v,dst,target::src).
Proof.
 intros old now [A B] [X Y] v target back.
 pose proof (restore_step pre h t live rest post a p x y pair root owner current index src dst) as U.
 pose proof (paired_round_trip pre h t live rest post a p x y pair root owner current index src dst) as R.
 cbv zeta in U,R. unfold installed,place in U,R. cbv zeta in U,R.
 cbn [fst snd] in A,B,X,Y. unfold lastUnit,old,now in A,B,X,Y.
 rewrite (RuleHistory.min_exact _ _ A),(RuleHistory.min_exact _ _ B) in U,R.
 rewrite (RuleHistory.min_exact _ _ X),(RuleHistory.min_exact _ _ Y) in R. auto.
Qed.
Theorem all_frames h t first rest a p x y n m pair owner index root current src dst :
 valid (h::t) (a,p) -> valid (first::rest) (x,y) ->
 let v:=shown (first::rest) (requireSide pair) current index x y in
 let target:=WholeReplay.make h t a p n m pair root owner in
 WholeReplay.wholeCycle v (target::src) dst=Some (v,dst,target::src).
Proof.
 intros [A B] [X Y] v target.
 pose proof (WholeReplay.whole_roundtrip h t first rest a p x y n m pair owner index root current src dst) as R.
 cbv zeta in R. unfold WholeReplay.project,WholeReplay.caret in R.
 cbn [fst snd] in A,B,X,Y. unfold lastUnit in A,B,X,Y.
 rewrite (RuleHistory.min_exact _ _ A),(RuleHistory.min_exact _ _ B),
         (RuleHistory.min_exact _ _ X),(RuleHistory.min_exact _ _ Y) in R. exact R.
Qed.

(* Source roots and immutable origin identities travel with the head.
   Siblings change ranks and widths only. *)
(* Store the actual surviving raw occurrences. A numeric label cannot
   witness which duplicate units still own their original spelling. *)
Require OwnerPath.
Record Side:=side { versionOf:NativeRoot; originOf:list OwnerPath.Run; cursorOf:Point }.
Record HeadState:=savedSide { parts:list (Span Paragraph); identity:Side }.
Definition install bs s:=side (versionOf s) (originOf s) (restorePoint bs (cursorOf s)).
Lemma install_exact bs s:valid bs (cursorOf s) -> install bs s=s.
Proof. intro V. unfold install. rewrite placed by exact V. now destruct s. Qed.
Definition moveSparse (bs:Blocks) current permit (src dst:list HeadState):=
 match src with
 | []=>None
 | h::tail=>match attempt bs permit (parts h) with
   | Some (ops,inverse)=>
       let restored:=replayParts ops bs in
       Some (restored,install restored (identity h),tail,savedSide inverse current::dst)
   | None=>None end end.
Theorem sparse_step bs current saved ops permit src dst :
 ops<>[] -> orderedParts (length bs) 0 0 ops permit=true ->
 valid bs (cursorOf current) -> valid (replayParts ops bs) (cursorOf saved) ->
 let inverse:=captureInverse 0 0 ops bs in let old:=replayParts ops bs in
 moveSparse bs current permit (savedSide ops saved::src) dst=
 Some (old,saved,src,savedSide inverse current::dst) /\
 forall check,orderedParts (length old) 0 0 inverse check=true ->
 moveSparse old saved check (savedSide inverse current::dst) src=
 Some (bs,current,dst,savedSide ops saved::src).
Proof.
 intros N E L R inverse old.
 pose proof (proj1 (every_accepted bs ops permit E)) as [D [I _]].
 fold old inverse in D,I. split.
 - cbn [moveSparse parts identity]. destruct ops;[contradiction|]. unfold attempt. rewrite E.
   now rewrite install_exact by exact R.
 - intros check O. assert (N':inverse<>[]) by (unfold inverse;destruct ops;[contradiction|discriminate]).
   cbn [moveSparse parts identity]. destruct inverse;[contradiction|]. unfold attempt.
   rewrite O,D,I. now rewrite install_exact by exact L.
Qed.
Theorem switch_after_restore bs s last l r :
 valid bs (cursorOf s) ->
 let '(a,p):=cursorOf (install bs s) in
 let shown:=SwitchMappingProgram.orderedRange a p last l r in
 SwitchMappingProgram.orderedRange (fst shown) (snd shown) (lastUnit bs) (Some a) (Some p)=cursorOf s.
Proof.
 intro V. rewrite install_exact by exact V.
 destruct (cursorOf s) as [a p]. apply SwitchMapping.unchanged_return;apply V.
Qed.
Print Assumptions observed.
Print Assumptions command_boundary.
Print Assumptions local_history.
Print Assumptions all_frames.
Print Assumptions sparse_step.
Print Assumptions switch_after_restore.
