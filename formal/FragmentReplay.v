(* A full local fragment is more than a row count. The inverse is captured
   on the live side before deletion; the restored data, including leading
   block properties, determine the document used by the next operation. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Native NativeEdit Kernel Transfer
 AuthoringProgram StopReplay FragmentState FragmentProgram FragmentRange
 Pieces Lifetime WriteState WriteExec WriteCommit.

(* Read a flat character and separator stream without a reference answer. *)
Fixpoint collectCells (ts:Tape) : list Glyph*Blocks :=
 match ts with
 | []=>([],[])
 | h::more=>let '(front,rest):=collectCells more in
            match h with
            | Ink g=>(g::front,rest)
            | Header fmt face0=>([],paragraphOf fmt face0 front::rest)
            end
 end.
Definition decode ts :=
 match collectCells ts with ([],bs)=>Some bs | _=>None end.
Lemma read_ink gs ts rest :
 collectCells ts=([],rest) -> collectCells (map Ink gs++ts)=(gs,rest).
Proof.
 intro H. induction gs as [|g gs IH];[exact H|].
 cbn [map app collectCells]. now rewrite IH.
Qed.
Lemma tape_exact bs : collectCells (tape bs)=([],bs).
Proof.
 induction bs as [|[bf cf gs] bs IH];[reflexivity|].
 cbn [tape paragraph initial letters collectCells]. now rewrite (read_ink gs _ _ IH).
Qed.
Lemma decode_exact bs : decode (tape bs)=Some bs.
Proof. unfold decode. now rewrite tape_exact. Qed.
Theorem no_format_collapse a b : tape a=tape b -> a=b.
Proof. intro E. pose proof (decode_exact a). rewrite E,decode_exact in H. now injection H. Qed.

(* The two endpoints are concrete serialized versions (not pending
   checkpoints). Origin identities remain independent of the characters. *)
Record Entry := entry {
 snap:Snapshot; projection:Stops; version:NativeRoot; provenance:nat
}.
Record View := shown {
 document:Blocks; stop:StopPosition; source:NativeRoot; origins:nat;
 anchor:nat; point:nat
}.
Definition prepare (v:View) (target:Entry) :=
 match transferStop (stop v) (projection target) with
 | None=>None
 | Some (next,back)=>
   match nativeInverse (document v) (snap target) (anchor v) (point v) with
   | None=>None
   | Some inverse=>Some ((target,next),entry inverse back (source v) (origins v))
   end
 end.

(* Local state, no geometry, no literal overlay and no stack trimming.
   None is a partial interpretation; in particular it is not a theorem
   that a failing native callback rolls back a preceding mutation. *)
Definition step (v:View) (src dst:list Entry) :=
 match nativeTransfer false src dst (prepare v) with
 | None=>None
 | Some ((target,next),leftStack,rightStack)=>
   match nativeRestore (document v) (snap target) false with
   | None=>None
   | Some data=>match decode data with
     | None=>None
     | Some bs=>
       let '(i,j):=nativeCaret (snap target) (length data) in
       Some (shown bs next (version target) (provenance target) i j,
             leftStack,rightStack)
     end
   end
 end.

Definition endpoint (pre:Blocks) h t (opposite:Blocks) a p pair root identity :=
 entry (saved (length pre) h t (S (length opposite)) a p) pair root identity.
Definition place pre h t post p :=
 Nat.min p (length (tape (pre++h::t++post))-1).
Definition installed pre h t post a p landing root identity :=
 let i:=place pre h t post a in let j:=place pre h t post p in
 shown (pre++h::t++post) landing root identity i j.

Theorem restore_step pre h t live rest post a p x y pair root identity current index src dst :
 let v:=shown (pre++live::rest++post) (requireSide pair) current index x y in
 let target:=endpoint pre h t rest a p pair root identity in
 let back:=endpoint pre live rest t x y (invertStops pair) current index in
 step v (target::src) dst=
   Some (installed pre h t post a p (restoreSide pair) root identity,src,back::dst).
Proof.
 intros v target back. unfold step,nativeTransfer,prepare,transferStop,v,target,endpoint.
 change (historyStep false false) with true. cbn [document projection snap stop anchor point].
 rewrite aligned,inverse_fragment. cbn [snap]. rewrite restore_fragment,decode_exact. reflexivity.
Qed.

Theorem wrong_stop_no_transfer v target src dst :
 stop v<>requireSide (projection target) -> step v (target::src) dst=None.
Proof.
 intro N. unfold step,nativeTransfer,prepare,transferStop.
 destruct (sameStop _ _) eqn:S;[apply same_position in S;contradiction|reflexivity].
Qed.

(* The redo uses only the output of the first actual step. Both the
   view and the returned stack carry the original, unrounded endpoints
   and each destination clamps its own anchor and focus independently. *)
Definition undoThenRedo v src dst :=
 match step v src dst with
 | None=>None
 | Some (intermediate,remaining,moved)=>step intermediate moved remaining
 end.
Theorem paired_round_trip pre h t live rest post a p x y pair root identity current index src dst :
 let v:=shown (pre++live::rest++post) (requireSide pair) current index x y in
 let target:=endpoint pre h t rest a p pair root identity in
 let i:=place pre h t post a in let j:=place pre h t post p in
 undoThenRedo v (target::src) dst=
   Some (installed pre live rest post x y (requireSide pair) current index,
         dst,endpoint pre h t rest i j pair root identity::src).
Proof.
 intros v target i j. unfold undoThenRedo,v,target.
 rewrite restore_step. cbv zeta.
 unfold installed at 1. cbv zeta.
 change (restoreSide pair) with (requireSide (invertStops pair)).
 rewrite restore_step,flip_twice. reflexivity.
Qed.

(* Connect the serialized endpoint to Edit::restore when Editor invokes
   the source restore callback. The on-disk line-ending basis belongs to
   the host. The text, cache and private spelling belong to the endpoint. *)
Definition restoreSource cap repair reads live (v:View) :=
 doRestore cap repair reads live (source v).
Definition installVersion cap live root :=
 replaceRoot cap (stamp live) (rootState (content root) (Pieces.spelling root)
     (cache root) (endingBasis (image live))).
Theorem paired_install cap repair reads host v :
 unchanged (stamp host) (atStart reads) -> unchanged (stamp host) (atSwap reads) ->
 restoreSource cap repair reads host v=installVersion cap host (source v).
Proof.
 intros X Y. unfold restoreSource. rewrite restore_exact. cbv zeta.
 assert (P:forall d,unchanged (stamp host) d ->
       liveAt (touch (stamp host) (image host)) d=true).
 { intros [s|] H;[|contradiction]. cbn [liveAt touch issued].
   destruct (SourceCall.equalTicket _ _);[reflexivity|]. unfold unchanged in H. congruence. }
 now rewrite (P _ X),(P _ Y).
Qed.
Print Assumptions no_format_collapse.
Print Assumptions restore_step.
Print Assumptions wrong_stop_no_transfer.
Print Assumptions paired_round_trip.
Print Assumptions paired_install.
