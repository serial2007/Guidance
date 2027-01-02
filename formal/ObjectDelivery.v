(* The bare image/formula branch of the range writer. The decoder
   receives only the final field substring and the reference context.
   Neither the number of objects nor their grouping is a decoder input. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering NativeEdit StringEditor Rank Balance
 Selection Restriction Damage CellSpellingProgram CellSpelling GapRoute ObjectRange.
Require PageSplice ObjectStream CellFieldProgram CellEdges CodeStream RecoveryPath RecoveryState
 RecoveryWindow ReceiptSelection StructuralProgram SourceMarkup ScopeBoundaries
 SeamReparse OwnerVersions GapProgram RecoveryBatch.

Fixpoint bare (atoms:list Atom) :=
 match atoms with []=>true|x::t=>andb (eligible (fst x)) (bare t) end.
Lemma bare_join x y:bare (x++y)=andb (bare x) (bare y).
Proof.
 induction x as [|h t IH];[reflexivity|].
 cbn [app bare]. now rewrite IH;destruct (eligible _).
Qed.
Theorem selected_objects cell pure read a z runs :forall p,
 bare (emitRange a z p runs)=true ->
 gather cell pure read a z p runs=Some (ObjectStream.wire (items cell pure read (emitRange a z p runs))).
Proof.
 induction runs as [|[f s] rest IH];intros p H;[reflexivity|].
 cbn [emitRange snd] in H. rewrite clip_literal,bare_join in H.
 apply andb_iff in H as [Head Rest].
 assert (Success:exists value,gather cell pure read a z p ((f,s)::rest)=Some value).
 { cbn [gather]. rewrite (IH _ Rest).
   destruct (clipped a z p (f,s)) as [|x xs];[now eexists|].
   cbn [map bare tag fst] in Head. apply andb_iff in Head as [X _].
   rewrite X. now eexists. }
 destruct Success as [value E]. pose proof (gathered _ _ _ _ _ _ _ _ E) as X. exact (eq_trans E (f_equal (@Some Text) X)).
Qed.

(* This is a specialization to unwrapped object runs. For mixed text,
   code, links or active styles this definition makes no dispatch claim. *)
Definition render cell pure read atoms:=ObjectStream.wire (items cell pure read atoms).
Definition unwrapped pure (read:Meta->Properties) f :=
 andb (negb (anchor (read f))) (orb (negb (formula f)) (orb pure (cssEmpty (read f)))).
Fixpoint simple pure read (xs:list Atom) :=
 match xs with []=>true|x::t=>andb (unwrapped pure read (fst x)) (simple pure read t) end.
Definition encodeInline w pure read atoms :=
 if andb (bare atoms) (simple pure read atoms) then render false pure read atoms else inline w atoms.
Definition dispatch w pure read :=
 writers (wholeCell w) (sliceCell w) (writeOwner w) (encodeInline w pure read).
Definition selectedAtoms b :=
 let x:=startRow b in
 emitRange (Nat.max (atStart b) (pos x)) (Nat.min (atStop b) (pos x+length (units x)))
           (pos x) (fragments x).
Definition eligibleRow pure read b :=
 firstField b=None /\ frame (startRow b)=None /\ verbatim b=false /\ ordinaryRow (startRow b)=true /\ codePast (startRow b)=None /\ visits b=[startRow b] /\
 pos (startRow b)<=atStart b /\ atStart b<atStop b /\
 atStop b<=pos (startRow b)+length (units (startRow b)) /\
 bare (selectedAtoms b)=true /\ simple pure read (selectedAtoms b)=true.
Theorem row_path old l r w b pure read :
 eligibleRow pure read b ->
 let row:=startRow b in let slots:=selectedAtoms b in
 let raw:=render false pure read slots in
 slots=interval (atStart b-pos row) (atStop b-pos row) (all (fragments row)) /\
 gather false pure read (atStart b) (atStop b) (pos row) (fragments row)=Some raw /\
 liveGap old l r (dispatch w pure read) b=isolate old l r (spans b) raw.
Proof.
 intros [_ [Grid [Plain [Body [NoCode [One [X [M [Y [Bare Simple]]]]]]]]]] row slots raw.
 assert (A:Nat.max (atStart b) (pos row)=atStart b) by now apply max_reverse.
 assert (Z:Nat.min (atStop b) (pos row+length (units row))=atStop b)
   by now apply StructuralRoute.min_exact.
 unfold raw,slots,selectedAtoms in *. fold row in Bare,Simple,One,Grid,NoCode|-*. rewrite A,Z in Bare,Simple|-*.
 split;[apply exact_fragments|]. split;[now apply selected_objects|].
 assert (PlainRow:ownsRow old l r b=false) by (unfold ownsRow;rewrite Body;reflexivity).
 unfold liveGap. rewrite PlainRow. fold row.
 assert (D:Nat.eqb (atStart b) (atStop b)=false).
 { destruct (Nat.eqb _ _) eqn:E;[|reflexivity]. apply eqb_true in E.
   rewrite E in M. exact (False_rect _ (Bridge.no_cycle M)). }
 assert (B:Nat.ltb (atStart b) (atStop b)=true) by (apply le_bool;exact M).
 rewrite D,Plain,One. destruct (Nat.eqb (pos row) (endPos b));
   cbn [andb flat_map];unfold perRow,deliver;rewrite self_equal,Grid,NoCode,A,Z;
   rewrite B;cbn [negb andb app dispatch inline];unfold encodeInline;now rewrite ScopeBoundaries.append_nil,Bare,Simple.
Qed.

Lemma protect_boundaries source l r spans raw :
 exists front back,isolate source l r spans raw=barrier front++raw++barrier back.
Proof.
 destruct raw as [|x t].
 - cbn [isolate]. unfold RecoveryPath.emptyWrite.
   destruct (andb _ _);[exists true,false|exists false,false];reflexivity.
 - cbn [isolate]. unfold spacer,barrier. do 2 eexists. reflexivity.
Qed.
Lemma object_cut source start stop l r protectedData :
 start<=l -> l<=r -> r<=stop -> stop<=length source ->
 let result:=StructuralProgram.replaceInside source start stop l r protectedData in
 selected result (l-start) (length protectedData)=protectedData.
Proof.
 intros A B C D result. unfold result,StructuralProgram.replaceInside,splice.
 assert (L:length (firstn (l-start) (selected source start (stop-start)))=l-start).
 { apply Reload.keep_length. rewrite SourceCall.selected_size.
   - apply sub_le,le_bool. exact (trans B C).
   - rewrite (SparseReplay.count_gap (trans A (trans B C))). now apply le_bool. }
 pose proof (copy_exact (firstn (l-start) (selected source start (stop-start))) protectedData
          (skipn (l-start+(r-l)) (selected source start (stop-start)))) as E.
 now rewrite L in E.
Qed.

Definition recorded source start stop b pure read obs wins chosen :=
 let '(a,z):=zone source start stop (firstRaw b) (lastRaw b) (erased b) in
 let '(l,r):=StructuralProgram.inner a z (firstRaw b) (lastRaw b) (erased b) in
 (exists win,ReceiptSelection.member win wins /\
    RecoveryWindow.accepted obs (context source start stop a z win) /\ chosen=proposal win) \/
 ((forall win,ReceiptSelection.member win wins ->
      ~RecoveryWindow.accepted obs (context source start stop a z win)) /\
   let atoms:=selectedAtoms b in
   let objects:=items false pure read atoms in
   let payload:=ObjectStream.wire objects in
   let protectedData:=isolate source l r (spans b) payload in
   length objects=length atoms /\
   selected chosen (l-start) (length protectedData)=protectedData /\
   (forall refs left right,
       decoded (SourceMarkup.tokens refs
          (ObjectStream.wire left++protectedData++ObjectStream.wire right))=
       map ObjectStream.wanted left++map ObjectStream.wanted objects++map ObjectStream.wanted right)).
Theorem live_object source start stop b pure read w obs wins :
 start<=stop ->stop<=length source ->eligibleRow pure read b ->
 recorded source start stop b pure read obs wins
   (bodyGap source start stop (dispatch w pure read) b obs wins).
Proof.
 intros A B G. unfold recorded,bodyGap. rewrite (proj1 G).
 pose proof (RecoveryWindow.zone_bound source _ _ (firstRaw b) (lastRaw b) (erased b) A B) as Bound.
 destruct (zone _ _ _ _ _ _) as [a z] eqn:V.
 destruct (StructuralProgram.inner _ _ _ _ _) as [l r] eqn:C.
 destruct Bound as [D [E [F [H [K _]]]]].
 destruct (RecoveryWindow.first_matching source start stop a z obs wins
    (StructuralProgram.replaceInside source start stop l r
        (liveGap source l r (dispatch w pure read) b))) as [[pre [win [t [M [_ [Q T]]]]]]|[N Y]].
 - left. exists win. split;[rewrite M;apply ReceiptSelection.member_append;right;now left|auto].
 - right. split;[exact N|].
   destruct (row_path source l r w b pure read G) as [_ [_ P]].
   cbv zeta. split;[apply ScopeBoundaries.map_length|]. split.
   + rewrite Y,P. apply object_cut;[exact (trans D E)|exact F|exact (trans H K)|exact B].
   + intros refs left right.
     destruct (protect_boundaries source l r (spans b)
       (ObjectStream.wire (items false pure read (selectedAtoms b)))) as [u [v W]].
     rewrite W,<-!app_assoc. apply joined.
Qed.
Print Assumptions live_object.

(* The extraction of the persisted slice uses the prefix length of
   all earlier accepted inputs. Changing an earlier object's encoded
   width cannot redirect this occurrence. *)
Definition object_at v requests next rank b w pure objects read wins :=
 let old:=OwnerVersions.raw v in let published:=OwnerVersions.raw next in
 exists l i t,
  RecoveryState.issuedTo v requests=l++i::t /\ length l=rank /\
  let from:=length (RecoveryBatch.prefix old 0 l (GapProgram.first i)) in
  let extracted:=selected published from (length (GapProgram.value i)) in
  extracted=GapProgram.value i /\
  if entire (GapProgram.first i) (GapProgram.past i) b then
    RecoveryState.entireExtent b /\ extracted=fullWrite w b
  else exists value,extracted=finish old (GapProgram.first i) b value /\
    skipn (length (leading old (GapProgram.first i) b value)) extracted=value /\
    recorded old (GapProgram.first i) (GapProgram.past i) b pure objects read wins value.
Definition object_receipts v requests next :=
 forall prefix suffix prev next_ missing b pure objects w read wins seen,
 let req:=RecoveryState.BodyInput prev next_ missing b (dispatch w pure objects) read wins seen in
 requests=prefix++req::suffix ->
 eligibleRow pure objects b ->
 object_at v requests next (length prefix) b w pure objects read wins.

Theorem saved_objects base capacity ceiling repair obs v requests rich next :
 RecoveryState.controls capacity v requests obs ->
 RecoveryState.outcome base capacity ceiling repair obs v requests rich next ->
 object_receipts v requests next.
Proof.
 intros [_ [H [Q _]]] [_ [_ [_ [R _]]]].
 intros prefix suffix prev next_ missing b pure objects w read wins seen req Decomp G. unfold object_at.
 destruct (R _ _ _ Decomp) as [l [i [t [U [L [D E]]]]]].
 pose proof (NoteOrder.derived_grants _ _ _ H Q) as Valid.
 destruct (RecoveryState.ordered_at _ _ _ _ Valid l i t U) as [A Z].
 exists l,i,t. split;[exact U|]. split;[exact L|]. cbv zeta. split;[exact E|].
 destruct D as [_ [_ Done]]. clear Decomp. rewrite E.
 assert (NoSpace:frameCounts (GapProgram.first i) (GapProgram.past i) b=None).
 { unfold frameCounts. destruct (slot b) as [[a z]|];[|reflexivity].
   destruct (frameSpaces b);[|reflexivity].
   pose proof G as [_ [_ [_ [_ [_ [_ [Lo [N [Hi _]]]]]]]]].
   destruct (andb _ _) eqn:Flag;[|reflexivity].
   apply andb_iff in Flag as [_ B].
   destruct (Nat.eqb (atStart b) (atStop b)) eqn:Equal.
   - apply eqb_true in Equal. rewrite Equal in N. exfalso. exact (PageSplice.separate N (le_n _)).
   - cbn [orb] in B. apply eqb_true in B. rewrite B,<-plus_n_O in Hi.
     exfalso. exact (PageSplice.separate N (trans Hi Lo)). }
 rewrite NoSpace in Done.
 destruct (entire (GapProgram.first i) (GapProgram.past i) b) eqn:Full.
 - exact (proj2 Done).
 - destruct Done as [Chosen [Slice _]].
 eexists. split;[exact Chosen|]. split;[exact Slice|].
 exact (live_object _ _ _ _ _ _ _ _ _ A Z G).
Qed.
Print Assumptions saved_objects.
