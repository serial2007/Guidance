(* An input declaration for the native direct-paste route has one
   structured payload, two directed endpoints and the observed host
   seams. Reconstruct both channels from the same declaration. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering Native NativeEdit StringEditor
 Rank Balance Selection Restriction Damage ScopeBoundaries OwnerVersions Kernel.
Require DirectPaste SourceSurvival Commands CommandProgram OwnerPath OwnerReplay
 ClipboardTransferProgram InlineOwners OwnerSequence OwnerPublication
 ClipboardDelivery SourceMarkup.
Record Request:=request {
 anchor:nat; focus:nat; incoming:list InlineOwners.Entry;
 before:bool; after:bool
}.
Definition lo x:=lowerEdge (anchor x) (focus x).
Definition hi x:=upperEdge (anchor x) (focus x).
Definition edge (split:bool):Text:=if split then ClipboardTransferProgram.gap else [].
Definition payload x:=edge (before x)++InlineOwners.wire (incoming x)++edge (after x).
Definition matches x cmd:=
 andb (andb (Nat.eqb (lo x) (DirectPaste.start cmd)) (Nat.eqb (hi x) (DirectPaste.past cmd)))
     (OwnerPath.equal (payload x) (units (DirectPaste.inserted cmd))).
Definition fresh x prior:=firstn (lo x) prior++payload x++skipn (hi x) prior.
Lemma bound x cmd :matches x cmd=true ->
 DirectPaste.start cmd=lo x /\ DirectPaste.past cmd=hi x /\
 units (DirectPaste.inserted cmd)=payload x.
Proof.
 unfold matches. rewrite !andb_iff. intros [[A B] E].
 apply eqb_true in A,B. apply OwnerReplay.equal_iff in E. auto.
Qed.
Definition receipt x v cmd u:=
 DirectPaste.start cmd=lo x /\ DirectPaste.past cmd=hi x /\
 raw u=fresh x (raw v) /\
 exists l old r,raw v=l++old++r /\ length l=lo x /\ length old=hi x-lo x /\
 raw u=l++payload x++r /\
 forall refs cuts,let src:=readFile (pieces cuts (raw u)) in
 OwnerPublication.receipt refs (selected src (lo x+length (edge (before x)))
       (length (InlineOwners.wire (incoming x)))) (incoming x) /\
 (forall left right,incoming x<>[] ->l++edge (before x)=OwnerPublication.leftEdge left ->
  edge (after x)++r=OwnerPublication.rightEdge right ->
  OwnerPublication.receipt refs src (left++incoming x++right)).
Theorem native x v cmd u:
 matches x cmd=true ->DirectPaste.published v cmd (raw u) ->receipt x v cmd u.
Proof.
 intro M. destruct (bound _ _ M) as [A [B P]].
 unfold DirectPaste.published,CommandProgram.publishPayload. rewrite A,B,P.
 intro Q. pose proof (SourceSurvival.published _ _ _ _ _ _ Q)
  as [l [old [r [V [U [L [K _]]]]]]].
 split;[exact A|]. split;[exact B|]. split.
 - rewrite Commands.arbitrary_slice in Q. unfold Commands.expected in Q.
   destruct (andb _ _);[|discriminate]. now injection Q.
 - exists l,old,r. split;[exact V|]. split;[exact L|]. split;[exact K|]. split;[exact U|].
   intros refs cuts src. unfold src. rewrite read_pieces,U. unfold payload.
   rewrite <-!app_assoc,<-L,<-length_app,(app_assoc l (edge (before x))).
   split;[rewrite copy_exact;apply OwnerPublication.read_back|].
   intros left right N X Y. rewrite X,Y,<-(OwnerPublication.assembled _ _ _ N).
   apply OwnerPublication.read_back.
Qed.
Print Assumptions native.
