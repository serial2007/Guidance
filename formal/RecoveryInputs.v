(* The recovery plan is computed on the very same pair of history
   images installed by record or merge. The reader and local writers are
   observations. Neither supplies the source cut or the input length. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native NativeEdit Operations Rendering StringEditor
 Rank Balance Selection Restriction Damage Origins Reload Pieces Lifetime WriteState
 WriteExec FragmentState GapProgram GapBinding GapRoute RecoverySites RecoveryState
 OwnerVersions IntermediateSeams.
Require MiddleProgram OwnerPath OwnerIndex SeparatorProgram RuleOwnerProgram ColumnKernel LocationLoop.
Require ObjectDelivery CapturedRows ReceiptProgram ReceiptSelection QtSliceProgram BodyProjection
 NoteOrder NoteProgram RecoveryPath QtSlices RecoveryBatch SourceSurvival.

Definition visible p bs:=
 BodyProjection.body p (map (QtSliceProgram.unitAt p) (CapturedRows.rawBlocks p bs)).
Definition viewAt p old now xs v:=
 let units:=CapturedRows.rawBlocks p now in
 ReceiptProgram.viewOf (visible p old) units (length units) (observed xs)
    (ReceiptProgram.lines v) (ReceiptProgram.tableAt v) (ReceiptProgram.blockAt v)
    (ReceiptProgram.successors v) (ReceiptProgram.oldGrid v) (ReceiptProgram.lineOffset v).
Record FieldData:=fieldData {
 firstLine:Row; finalLine:Row; exposure:bool; oldFence:bool; walk:list Row;
 fieldAt:option GapRoute.Cell; alternatives:list Window
}.
Record Context:=context {
 retained:list GapBinding.retained;
 meta:ReceiptProgram.View;
 itemRows:list nat; frames:list SeparatorProgram.Frame; lexical:GapBinding.Map; rules:list (nat*RuleOwnerProgram.Row);
 witnesses:GapBinding.Delta->FieldData;
 slots:list Address; code:RecoveryPath.CodeEdges;
 otherWriters:Writers; objectFields:CellSpellingProgram.Meta->ObjectRange.Properties;
 dictionary:CapturedRows.Dictionary; pure:bool;
 reparse:Text->Blocks;
 currentAt:InputSite->Live;
 commitChecks:Readings; repair:WriteState.Reconcile; rich:Text
}.
Module E:=SeparatorProgram.
Definition edgeAt c p old source i:=
 E.classify source (visible p old) (ReceiptProgram.lines (meta c)) (rules c) (retained c) i.
Definition column c p old source i:=
 E.resolve (edgeAt c p old source i) (lexical c i).

(* The structural token is resolved before the request is constructed.
   Recompute both caller cuts from the same retained run sequence. *)
Definition separated c p old source d :=
 let cuts:=bounds (length source) (length (visible p old)) (column c p old source) d in
 let span:=recover (preceding cuts) (next cuts) (beginAt cuts) (final cuts)
                   (missingLeft cuts) false in
 (forall i, oldFirst d=S i ->
    match edgeAt c p old source i with
    | E.Exit _ z true physical=>fst span=(if physical then S z else z)
    | E.Bar _ z=>fst span=z
    | _=>True end) /\
 (match edgeAt c p old source (oldLimit d) with
    | E.Exit a _ true _ | E.Bar a _=>snd span=a
    | _=>True end) /\
 (match edgeAt c p old source (oldFirst d) with
    | E.Bar a _=>beginAt cuts=Some a
    | E.Exit _ z false physical=>beginAt cuts=(if physical then Some z else None)
    | _=>True end) /\
 (oldFirst d<oldLimit d ->
   match edgeAt c p old source (oldLimit d-1) with
   | E.Bar _ z=>afterOf (final cuts)=z
   | _=>True end).

Lemma shape c p old source i:
 match edgeAt c p old source i with
 | E.Plain=>True
 | E.Bar a z | E.Exit a z _ _=>Nat.ltb i (length (visible p old))=true /\ a<z end.
Proof.
 unfold edgeAt,E.classify. destruct (andb _ _) eqn:V;[|exact I].
 apply andb_iff in V as [V _].
 destruct (RuleOwnerProgram.ruleAt _ _) as [r|].
 - destruct (RuleOwnerProgram.inside _ _) eqn:A;[|exact I].
   apply andb_iff in A as [L _]. split;[exact V|now apply le_bool].
 - destruct (ReceiptProgram.readLine _ _) as [r|];[|exact I].
   destruct (andb _ _) eqn:A;[|exact I]. apply andb_iff in A as [_ [L _]%andb_iff].
   split;[exact V|now apply le_bool].
Qed.
Theorem structural_bounds c p old source d: separated c p old source d.
Proof.
 assert (L:forall a b c e,fst (recover (Some a) b c e false false)=S a)
   by (intros a b t e;destruct t;reflexivity).
 assert (R:forall a b c e m,snd (recover a (Some b) c e m false)=b)
   by (intros a b t e m;destruct t,m;reflexivity).
 unfold separated,bounds,column. cbn zeta.
 split.
 - intros i Eq. rewrite Eq. pose proof (shape c p old source i) as H.
   destruct (edgeAt c p old source i) as [|a [|z]|a [|z] [|] [|]];try exact I;
     destruct H as [H T];try solve [inversion T];cbn [preceding missingLeft E.resolve ColumnKernel.edgeAvailable orb option_map];
     rewrite L;destruct z;reflexivity.
 - split.
   + pose proof (shape c p old source (oldLimit d)) as H.
     destruct (edgeAt c p old source (oldLimit d)) as [|a z|a z [|] [|]];try exact I;
       rewrite (proj1 H);cbn [E.resolve ColumnKernel.edgeAvailable ColumnKernel.edgeFirst
         orb option_map LocationLoop.first next];
       apply R.
   + split.
     * pose proof (shape c p old source (oldFirst d)) as H.
       destruct (edgeAt c p old source (oldFirst d)) as [|a z|a z [|] [|]];try exact I;
         rewrite (proj1 H);reflexivity.
     * intro LT. rewrite (proj1 (le_bool _ _) LT) || idtac.
       pose proof (shape c p old source (oldLimit d-1)) as H.
       destruct (edgeAt c p old source (oldLimit d-1)) as [|a [|z]|];try exact I;
         destruct H as [_ T];[inversion T|].
       unfold Nat.ltb. rewrite (proj1 (le_bool _ _) LT). destruct z;reflexivity.
Qed.

Definition isolatedRow previousText nextText d :=
 let first:=previous previousText (oldFirst d) in
 let stop:=following previousText (oldLimit d) in
 splice (selected previousText first (stop-first))
   (oldFirst d-first) (oldLimit d-oldFirst d)
   (selected nextText (newFirst d) (newLimit d-newFirst d)).
Definition query c p old now d :=
 let f:=witnesses c d in
 let lo:=pos (firstLine f) in let hi:=pos (finalLine f) in
 let read:=CapturedRows.capture (dictionary c) (pure c) p in
 reader (isolatedRow (visible p old) (visible p now) d)
   (selected (visible p now) lo (hi+length (units (finalLine f))-lo))
   (read (CapturedRows.between lo hi 0 now))
   (fun wire=>let found:=reparse c wire in (visible p found,read found)).
(* The separator between a closing frame and the next paragraph has
   no cell glyph. Derive its raw bounds from the old table inventory,
   and its two counts from the same retained/live revision pair. *)
Module R:=ReceiptProgram.
Definition afterLFs s i:=
 MiddleProgram.scan (fun k=>andb (Nat.ltb k (length s)) (Nat.eqb (get s k) LF)) S (length s) i.
Definition blankRoot v i:=
 let b:=R.blockAt v i in
 andb (andb (R.validRow b) (R.emptyBlock b))
      (andb (andb (R.isBody b) (negb (R.literalRow b))) (negb (R.hasFrame v i))).
Definition frameInput c p old now source d:=
 let base:=visible p old in let live:=visible p now in
 let v:=viewAt p old now (retained c) (meta c) in
 let x:=oldFirst d in let y:=newFirst d in
 let a:=MiddleProgram.scan (fun n=>andb (Nat.ltb 0 n) (blankRoot v (n-1))) Nat.pred y y in
 let z:=MiddleProgram.scan (blankRoot v) S (length live) a in
 let previous:=x-(y-a) in let right:=afterLFs base previous in
 if andb (andb (Nat.ltb 0 previous) (Nat.ltb 0 a))
          (andb (andb (Nat.leb (oldLimit d) right) (Nat.ltb right (length base)))
                (andb (Nat.leb (newLimit d) z) (Nat.ltb z (length live)))) then
 match R.tableAt v (a-1) with
 | None=>None
 | Some t=>match R.resolveGrid v t with
   | None=>None
   | Some ownership=>
     let start:=snd (R.extent ownership) in let end_:=afterLFs source start in
     let feeds:=end_-start in
     let marker:=end_+length continuationMarker in
     let joined:=andb (Nat.leb feeds 2)
       (OwnerPath.equal (selected source end_ (length continuationMarker)) continuationMarker) in
     let past:=if joined then afterLFs source marker else end_ in
     if andb (andb (Nat.eqb (S (R.newEnd ownership)) a) (Nat.eqb (S (R.oldEnd ownership)) previous))
         (andb (andb (atIndex (R.originalAt (R.retained v) z) right)
                     (andb (negb (R.hasFrame v z)) (Nat.eqb (R.blockStart (R.blockAt v y)) y)))
           (andb (andb (Nat.ltb 0 feeds) (Nat.ltb past (length source)))
              (andb (if joined then Nat.ltb marker past else true)
                    (Nat.eqb (right-previous) (if joined then 0 else Nat.max 1 (feeds-2)))))) then
       Some (E.span x (oldLimit d) start past,(right-previous,z-a))
     else None
   end end
 else None.
Definition intervals c p old now source d:=
 let base:=E.ranges (ReceiptProgram.lines (meta c)) (rules c) (frames c)
                  (ReceiptProgram.lineOffset (meta c)) (E.itemRanks (dictionary c) old 0) (itemRows c) in
 match frameInput c p old now source d with
 | Some (span,_)=>span::base |None=>base end.
Definition boundAt c p old now source d:=
 E.slot (length (visible p old)) (length (source:Text)) (intervals c p old now source d) d.
Definition rowInput c p old now (source:Text) d :=
 let cuts:=bounds (length source) (length (visible p old)) (column c p old source) d in
 let f:=witnesses c d in
 body (newFirst d) (newLimit d) (Nat.ltb (oldFirst d) (oldLimit d))
   (match boundAt c p old now source d with Some _=>None | None=>beginAt cuts end)
   (match boundAt c p old now source d with Some _=>None | None=>final cuts end) (firstLine f) (pos (finalLine f)) (opaque (firstLine f)) (orb (exposure f) (oldFence f))
   (walk f) (fieldAt f) (code c) (slots c)
   (GapRoute.terminal (visible p old) source (ReceiptProgram.lines (meta c)) (oldFirst d))
   (boundAt c p old now source d)
   now (option_map snd (frameInput c p old now source d)) (frame (finalLine f))
   (ReceiptProgram.blockAt (meta c) (newFirst d)) (ReceiptProgram.blockAt (meta c) (newLimit d)).
Definition requested c p old now (source:Text) i :=
 let obs:=currentAt c i in
 match i with
 | Annotation note=>Hidden (NoteProgram.first note) (NoteProgram.past note)
                           (NoteProgram.payload note) obs
 | Region d=>
   let cuts:=bounds (length source) (length (visible p old)) (column c p old source) d in
   BodyInput (preceding cuts) (next cuts) (missingLeft cuts)
    (rowInput c p old now source d)
    (ObjectDelivery.dispatch (otherWriters c) (pure c) (objectFields c))
    (query c p old now d) (alternatives (witnesses c d)) obs
 end.
Definition bindings c p old now v :=
 sites (length (raw v)) (length (visible p old)) (length (CapturedRows.rawBlocks p now))
       0 0 (retained c).
Definition requests c p old now v list_ :=map (requested c p old now (raw v)) list_.
Definition origin c p old now :=
 edited (length (visible p old)) (length (CapturedRows.rawBlocks p now)) (retained c).

Fixpoint sampled ticket c list_ :=
 match list_ with []=>True | i::t=>unchanged ticket (currentAt c i) /\ sampled ticket c t end.
Lemma notes_live c p old now v list_ :
 let req:=requests c p old now v list_ in
 NoteOrder.notes (pendingOf v req)=emitted list_ /\
 (sampled (stamp (store v)) c list_ ->NoteOrder.live (stamp (store v)) (pendingOf v req)).
Proof.
 unfold requests,pendingOf. induction list_ as [|[d|m] t [N L]];[cbn;auto| |].
 - cbn [map requested prepare]. destruct (originalSpan _ _ _ _).
   split;[exact N|]. intros [H T]. exact (conj H (L T)).
 - destruct m. split;[cbn [map prepare requested NoteOrder.notes emitted NoteProgram.first NoteProgram.past NoteProgram.payload];now f_equal|]. intros [H T]. exact (conj H (L T)).
Qed.
Definition ready cap c p old now v list_ :=
 origin c p old now /\
 NoteOrder.History (raw v) (hidden (retained c)) /\
 SourceCallProgram.hasLegacyFooter (raw v)=false /\
 sampled (stamp (store v)) c list_ /\
 peak (schedule v (requests c p old now v list_))<=cap /\
 unchanged (stamp (store v)) (WriteState.atStart (commitChecks c)) /\
 unchanged (stamp (store v)) (atSwap (commitChecks c)).
Lemma permitted cap c p old now v list_ :
 bindings c p old now v=Some list_ ->ready cap c p old now v list_ ->
 controls cap v (requests c p old now v list_) (commitChecks c).
Proof.
 intros B [_ [H [F [L T]]]]. destruct (notes_live c p old now v list_) as [N K].
 split;[exact F|]. split.
 - rewrite N. rewrite (hidden_sites _ _ _ _ _ _ _
      (annotation_order _ _ _ (NoteOrder.every_note _ _ H)) B). exact H.
 - exact (conj (K L) T).
Qed.

(* The very same extent controls both the normal grant and the recovery
   writer. Conflicting records are distinguished from an unbound column. *)
Definition reserved c p old now source d :=
 let b:=rowInput c p old now source d in
 let n:=length (visible p old) in let size:=length source in
 let x:=oldFirst d in let z:=oldLimit d in
 let cuts:=bounds size n (column c p old source) d in
 match slot b with
 | None=>separated c p old source d /\
     (OwnerIndex.absent n size x z (intervals c p old now source d) \/ OwnerIndex.ambiguous n size x z (intervals c p old now source d))
 | Some (a,h)=>
   OwnerIndex.unique n size x z (intervals c p old now source d) a h /\
   ReceiptSelection.member (E.span x z a h) (intervals c p old now source d) /\
   x<=z /\ z<=n /\ a<h /\ h<=size /\
   originalSpan (preceding cuts) (next cuts) (missingLeft cuts) b=(a,h) /\
   forall l r,entire l r b=true->l=a /\ r=h
 end.
Lemma issued_span c p old now source d:reserved c p old now source d.
Proof.
 unfold reserved. cbv zeta.
 pose proof (OwnerIndex.classify (length (visible p old)) (length source)
             (oldFirst d) (oldLimit d) (intervals c p old now source d)) as H.
 unfold originalSpan,entire. cbn [rowInput slot]. unfold boundAt,E.slot.
 destruct (E.lookup _ _ _ _ _) as [| |a h] eqn:L.
 - split;[apply structural_bounds|now left].
 - split;[apply structural_bounds|now right].
 - destruct (OwnerIndex.exact _ _ _ _ _ _ _ H) as [M [X [Z [A B]]]].
   refine (conj H (conj M (conj X (conj Z (conj A (conj B (conj eq_refl _))))))).
   intros l r G. apply andb_iff in G as [[I J]%andb_iff _]. apply eqb_true in I,J;auto.
Qed.
Definition derived c p old now v list_ :=
 let source:=raw v in let snapshot:=viewAt p old now (retained c) (meta c) in
 emitted list_=hidden (retained c) /\
 (forall d,ReceiptSelection.member (Region d) list_->reserved c p old now source d) /\
 (forall d,ReceiptSelection.member (Region d) list_ <->
    ReceiptSelection.isGap snapshot (observed (retained c)) 0 0
      (oldFirst d) (oldLimit d) (newFirst d) (newLimit d) /\ necessary d).
Theorem issued_exact c p old now v list_ :
 bindings c p old now v=Some list_ ->
 NoteOrder.History (raw v) (hidden (retained c)) ->
 derived c p old now v list_.
Proof.
 intros B H. split.
 - exact (hidden_sites _ _ _ _ _ _ _ (annotation_order _ _ _ (NoteOrder.every_note _ _ H)) B).
 - split;[intros;apply issued_span|]. exact (visible_sites (length (raw v)) (viewAt p old now (retained c) (meta c))
         (retained c) 0 0 list_ (le_0_n _) (le_0_n _) B).
Qed.

Definition nextVersion ceiling c p old now v list_:=
 advanceVersion ceiling v (rich c) (schedule v (requests c p old now v list_)).
Definition object_positions c p old now v w list_ :=
 forall pre d post,list_=pre++Region d::post ->
 let b:=rowInput c p old now (raw v) d in
 ObjectDelivery.eligibleRow (pure c) (objectFields c) b ->
 ObjectDelivery.object_at v (requests c p old now v list_) w (length pre) b (otherWriters c)
    (pure c) (objectFields c) (query c p old now d) (alternatives (witnesses c d)).
Lemma generated_objects c p old now v w list_ :
 ObjectDelivery.object_receipts v (requests c p old now v list_) w ->
 object_positions c p old now v w list_.
Proof.
 intros H pre d post E b G.
 set (cuts:=bounds (length (raw v)) (length (visible p old)) (column c p old (raw v)) d).
 pose proof (H (requests c p old now v pre) (requests c p old now v post)
    (preceding cuts) (next cuts) (missingLeft cuts) b (pure c) (objectFields c)
    (otherWriters c) (query c p old now d) (alternatives (witnesses c d))
    (currentAt c (Region d))) as K.
 cbv zeta in K. unfold requests in K. rewrite ScopeBoundaries.map_length in K.
 apply K;[rewrite E,QtSlices.mapped_join;reflexivity|exact G].
Qed.
Definition finished base capacity ceiling c p old now v w :=
 exists list_,bindings c p old now v=Some list_ /\ derived c p old now v list_ /\
 outcome base capacity ceiling (repair c) (commitChecks c) v
          (requests c p old now v list_) (rich c) w /\
 object_positions c p old now v w list_.
Theorem derived_delivery base capacity ceiling c p old now v list_ :
 validVersion base ceiling capacity v ->
 bindings c p old now v=Some list_ ->ready capacity c p old now v list_ ->
 finished base capacity ceiling c p old now v (nextVersion ceiling c p old now v list_).
Proof.
 intros V B R.
 exists list_. split;[exact B|].
 split;[exact (issued_exact _ _ _ _ _ _ B (proj1 (proj2 R)))|].
 pose proof (permitted _ _ _ _ _ _ _ B R) as P.
 pose proof (recover_version _ _ _ (repair c) _ _ _ (rich c) V P) as K.
 split;[exact K|apply generated_objects;exact (ObjectDelivery.saved_objects _ _ _ _ _ _ _ _ _ P K)].
Qed.
