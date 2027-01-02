(* A directed cursor belongs to the stored version. Never project a
   notification width into a selection. Both endpoints are independent
   of the order in which individual fragment intervals are replayed. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance Selection Restriction Damage FragmentState AuthoringProgram Pieces CellCutsProgram SeriesProgram RefHistoryProgram SparseReplay.
Require TraceHistory SwitchMappingProgram RuleHistory.

Definition lastUnit bs:=length (tape bs)-1.
Definition valid bs (p:Point):=fst p<=lastUnit bs /\ snd p<=lastUnit bs.
Definition restorePoint bs (p:Point):Point:=
 (Nat.min (fst p) (lastUnit bs),Nat.min (snd p) (lastUnit bs)).
Theorem placed bs p: valid bs p -> restorePoint bs p=p.
Proof.
 destruct p as [a z]. intros [A Z]. unfold restorePoint.
 rewrite (RuleHistory.min_exact _ _ A),(RuleHistory.min_exact _ _ Z). reflexivity.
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
