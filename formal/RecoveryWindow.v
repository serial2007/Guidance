(* All four searches can read context. None can enlarge the grant,
   including if the observed columns are missing or reversed. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native NativeEdit Operations Rendering StringEditor
 Rank Balance Selection Restriction Damage Reload MiddleProgram GapRoute.
Require RefHistory SparseReplay StructuralRoute PageSplice RecoveryBounds.

Lemma forward test bound fuel : (forall i,test i=true ->i<bound) ->
 forall x,x<=bound ->bound<=x+fuel ->
 let p:=scan test S fuel x in x<=p /\ p<=bound /\ test p=false.
Proof.
 intro T. induction fuel as [|k IH];intros x L C;cbn [scan].
 - rewrite <-plus_n_O in C. destruct (test x) eqn:E.
   + exfalso. exact (PageSplice.separate (T x E) C).
   + auto using le_n.
 - destruct (test x) eqn:E;[|auto using le_n].
   rewrite <-plus_n_Sm in C. destruct (IH (S x) (T x E) C) as [A B].
   exact (conj (trans (le_S _ _ (le_n x)) A) B).
Qed.
Lemma backward test bound fuel : (forall i,test i=true ->bound<i) ->
 forall x,bound<=x ->x<=bound+fuel ->
 let p:=scan test Nat.pred fuel x in bound<=p /\ p<=x /\ test p=false.
Proof.
 intro T. induction fuel as [|k IH];intros x L C;cbn [scan].
 - rewrite <-plus_n_O in C. destruct (test x) eqn:E.
   + exfalso. exact (PageSplice.separate (T x E) C).
   + auto using le_n.
 - destruct (test x) eqn:E;[|auto using le_n].
   specialize (T x E). rewrite <-plus_n_Sm in C. destruct x;[inversion T|].
   destruct (IH x (le_S_n _ _ T) (le_S_n _ _ C)) as [A [B F]].
   exact (conj A (conj (le_S _ _ B) F)).
Qed.
Lemma prev_bound source i : previous source i<=i.
Proof.
 unfold previous. refine (proj1 (proj2 (backward _ 0 i _ i (le_0_n _) (le_n _)))).
 intros p H. apply andb_iff in H. now apply le_bool,H.
Qed.
Lemma next_bound source i : i<=length source ->i<=following source i.
Proof.
 intro I. unfold following. refine (proj1 (forward _ (length source) (length source) _ i I _)).
 - intros p H. apply andb_iff in H. now apply le_bool,H.
 - rewrite comm. apply plus_left.
Qed.
Lemma chosen a z i : includes a z i=true ->
 a<=GapBinding.startOf i /\ GapBinding.afterOf i<=z /\
 GapBinding.startOf i<=GapBinding.afterOf i.
Proof.
 destruct i as [k|];[|discriminate]. cbn [includes GapBinding.startOf GapBinding.afterOf].
 intros H. apply andb_iff in H as [L R]. apply le_bool in L,R. auto using le_S.
Qed.
Lemma original_edges source a z x y erased :
 a<=z ->z<=length source ->
 let l:=lowEdge source a z x erased in
 let r:=highEdge source l z y erased in a<=l /\ l<=r /\ r<=z.
Proof.
 intros A Z l r.
 assert (L:a<=l /\ l<=z).
 { unfold l,lowEdge. destruct (andb _ _) eqn:E;[|auto using le_n].
   apply andb_iff in E as [_ H]. apply chosen in H as [_ [U T]].
   split;[apply RecoveryBounds.left_max|].
   exact (max_up A (trans (prev_bound _ _) (trans T U))). }
 destruct L as [P Q]. split;[exact P|]. unfold r,highEdge.
 destruct (andb _ _) eqn:E;[|auto using le_n].
 apply andb_iff in E as [_ H]. apply chosen in H as [X [Y K]].
 split;[apply RefHistory.lowerMin;[exact Q|]|apply RefHistory.minL].
 exact (trans X (trans K (next_bound _ _ (trans Y Z)))).
Qed.
Theorem zone_bound source start stop x y removed :
 start<=stop ->stop<=length source ->
 let '(a,z):=zone source start stop x y removed in
 let '(l,r):=StructuralProgram.inner a z x y removed in
 start<=a /\ a<=l /\ l<=r /\ r<=z /\ z<=stop /\ (removed=false ->r=l).
Proof.
 intros A Z. pose proof (original_edges source _ _ x y removed A Z) as [L [M R]].
 unfold zone. set (i:=lowEdge _ _ _ _ _) in *. set (j:=highEdge _ _ _ _ _) in *.
 assert (P:forall q,indentation source j x q=true -> q<j).
 { intros q H. apply andb_iff in H as [[B _]%andb_iff _]. now apply le_bool. }
 destruct (forward _ j (j-i) P i M ltac:(rewrite (SparseReplay.count_gap M);apply le_n))
   as [I [J _]].
 set (a:=scan _ S _ i) in *.
 assert (Q:forall q,ending source a y q=true ->a<q).
 { intros q H. apply andb_iff in H as [[B _]%andb_iff _]. now apply le_bool. }
 destruct (backward _ a (j-a) Q j J ltac:(rewrite (SparseReplay.count_gap J);apply le_n))
    as [K [T _]].
 pose proof (@StructuralRoute.no_widen _ _ x y removed K) as D.
 destruct (StructuralProgram.inner _ _ _ _ _).
 split;[exact (trans L I)|]. destruct D as [F [G [H U]]].
 exact (conj F (conj G (conj H (conj (trans T R) U)))).
Qed.
Print Assumptions zone_bound.

Require OwnerReplay SemanticProjection SemanticChange AuthoredFormat ReceiptSelection.
Lemma locate_sound a z c owners entry :
 locate a z c owners=Some entry ->
 ReceiptSelection.member entry owners /\ key entry=c /\
 a<=rawFirst entry /\ rawFirst entry<=rawPast entry /\ rawPast entry<=z.
Proof.
 induction owners as [|h t IH];[discriminate|].
 cbn [locate]. destruct (available _ _ _ _) eqn:E.
 - intro D. injection D as <-. split;[now left|].
   unfold available,sameCell in E.
   apply andb_iff in E as [[[T R]%andb_iff C]%andb_iff [A G]%andb_iff].
   apply eqb_true in T,R,C. split.
   + destruct (key h),c. cbn in T,R,C. congruence.
   + apply le_bool in A. apply grant_inside in G as [L [U N]].
     pose proof (add_within _ _ _ U N) as Z. rewrite (SparseReplay.count_gap A) in Z.
     apply le_bool in L,Z. auto.
 - intro D. destruct (IH D). split;[now right|assumption].
Qed.
Definition accepted read wire :=
 let '(text,rows_):=inspect read wire in
 text=isolated read /\ text=live read /\
 map SemanticProjection.signature (blocks read)=map SemanticProjection.signature rows_ /\
 blocks read<>[] /\ SemanticProjection.completeRows (blocks read) /\
 SemanticProjection.completeRows rows_ /\
 forall mode,AuthoredFormat.sameAttributes mode (blocks read) rows_.
Lemma accurate read wire :
 matches read wire=true <->accepted read wire.
Proof.
 unfold matches,accepted. destruct (inspect _ _) as [text rs].
 rewrite !andb_iff,!OwnerReplay.equal_iff. split.
 - intros [[A B] G]. pose proof (AuthoredFormat.all_attributes _ _ G).
   apply SemanticProjection.all_rows in G. tauto.
 - intros H. rewrite SemanticProjection.all_rows. tauto.
Qed.
Theorem first_matching source start stop a z read wins fallback :
 let result:=tryAll source start stop a z read wins fallback in
 (exists pre w post,wins=pre++w::post /\
   (forall other,ReceiptSelection.member other pre ->
       ~accepted read (context source start stop a z other)) /\
   accepted read (context source start stop a z w) /\ result=proposal w) \/
 ((forall w,ReceiptSelection.member w wins ->
      ~accepted read (context source start stop a z w)) /\ result=fallback).
Proof.
 induction wins as [|h t IH].
 - right. split;[intros w M;contradiction|reflexivity].
 - cbn [tryAll]. destruct (matches _ _) eqn:M.
   + left. exists [],h,t. split;[reflexivity|]. split;[intros w H;contradiction|].
     split;[now apply accurate|reflexivity].
   + assert (N:~accepted read (context source start stop a z h)) by
       (intro A;apply accurate in A;congruence).
     destruct IH as [[l [x [r [D [F T]]]]]|[F T]].
     * left. exists (h::l),x,r. split;[cbn;now rewrite D|].
       split;[intros w [->|P];auto|exact T].
     * right. split;[intros w [->|P];auto|exact T].
Qed.
Print Assumptions first_matching.

Definition interior source start stop b l r :=
 let '(a,z):=zone source start stop (firstRaw b) (lastRaw b) (erased b) in
 StructuralProgram.inner a z (firstRaw b) (lastRaw b) (erased b)=(l,r).
Definition inField c b :=
 availableField b=true /\ valid c=true /\ beginCell c<=atStart b /\ atStart b<=atStop b /\ atStop b<=endCell c.
Definition useField c b:=
 andb (availableField b) (andb (valid c) (ScopeProgram.inside (atStart b) (atStop b) (beginCell c) (endCell c))).
Lemma inside_iff c b:useField c b=true <->inField c b.
Proof.
 unfold useField,inField,ScopeProgram.inside. rewrite !andb_iff,<-!le_bool. tauto.
Qed.
Definition general b :=
 forall c,firstField b=Some c -> ~inField c b.

Inductive Delivery source start stop w b read candidates : Text->Prop:=
 | whole_field c entry:
   firstField b=Some c ->inField c b ->locate start stop (name c) (owners b)=Some entry ->
   ReceiptSelection.member entry (owners b) ->key entry=name c ->
   start<=rawFirst entry ->rawFirst entry<=rawPast entry -> rawPast entry<=stop ->
   Delivery source start stop w b read candidates
     (StructuralProgram.replaceInside source start stop (rawFirst entry) (rawPast entry) (wholeCell w (name c)))
 | field_slice c a z:
   firstField b=Some c ->locate start stop (name c) (owners b)=None ->inField c b ->
   interior source start stop b a z ->
   start<=a ->a<=z ->z<=stop ->
   let value:=sliceCell w (name c) (atStart b) (atStop b) in
   Delivery source start stop w b read candidates
     (StructuralProgram.replaceInside source start stop a z
       (if verbatim b then value else isolate source a z (spans b) value))
 | matching a z pre t post :
   general b ->zone source start stop (firstRaw b) (lastRaw b) (erased b)=(a,z) ->
   candidates=pre++t::post ->
   (forall earlier,ReceiptSelection.member earlier pre ->
         ~accepted read (context source start stop a z earlier)) ->
   accepted read (context source start stop a z t) ->
   Delivery source start stop w b read candidates (proposal t)
 | from_live a z l r :
   general b ->zone source start stop (firstRaw b) (lastRaw b) (erased b)=(a,z) ->
   (forall t,ReceiptSelection.member t candidates ->
         ~accepted read (context source start stop a z t)) ->
   StructuralProgram.inner a z (firstRaw b) (lastRaw b) (erased b)=(l,r) ->
   start<=l ->l<=r ->r<=stop ->
   Delivery source start stop w b read candidates
     (StructuralProgram.replaceInside source start stop l r (liveGap source l r w b)).
Theorem classified source start stop w b read candidates :
 start<=stop ->stop<=length source ->
 Delivery source start stop w b read candidates (bodyGap source start stop w b read candidates).
Proof.
 intros A Z. pose proof (zone_bound source start stop (firstRaw b) (lastRaw b) (erased b) A Z) as K.
 unfold bodyGap. destruct (zone _ _ _ _ _ _) as [a z] eqn:U.
 destruct (StructuralProgram.inner _ _ _ _ _) as [l r] eqn:C.
 destruct K as [K [L [M [N [T _]]]]].
 pose proof (trans K L) as P. pose proof (trans N T) as Q.
 assert (D:general b ->
  Delivery source start stop w b read candidates
   (tryAll source start stop a z read candidates
     (StructuralProgram.replaceInside source start stop l r (liveGap source l r w b)))).
 { intro G. destruct (first_matching source start stop a z read candidates
      (StructuralProgram.replaceInside source start stop l r (liveGap source l r w b))) as
      [[pre [t [post [B [F [H E]]]]]]|[F E]].
   - rewrite E. exact (matching _ _ _ _ _ _ _ a z pre t post G U B F H).
   - rewrite E. exact (from_live _ _ _ _ _ _ _ a z l r G U F C P M Q). }
 destruct (firstField b) as [c|] eqn:X.
 - fold (useField c b). destruct (useField c b) eqn:F.
   + apply inside_iff in F. destruct (locate _ _ _ _) as [e|] eqn:Y.
     * destruct (locate_sound _ _ _ _ _ Y) as [H [I [J [S V]]]].
       exact (whole_field _ _ _ _ _ _ _ c e X F Y H I J S V).
     * apply (field_slice _ _ _ _ _ _ _ c l r X Y F);try assumption.
       unfold interior. now rewrite U.
   + apply D. intros f E. rewrite X in E. injection E as <-.
     intro V. apply inside_iff in V. congruence.
 - apply D. intros c E. congruence.
Qed.

Theorem crosses_cell source start stop b c w read wins :
 firstField b=Some c ->endCell c<atStop b ->
 let '(a,z):=zone source start stop (firstRaw b) (lastRaw b) (erased b) in
 let '(l,r):=StructuralProgram.inner a z (firstRaw b) (lastRaw b) (erased b) in
 bodyGap source start stop w b read wins =
 tryAll source start stop a z read wins
   (StructuralProgram.replaceInside source start stop l r (liveGap source l r w b)).
Proof.
 intros E B. unfold bodyGap. destruct (zone _ _ _ _ _ _) as [a z].
 destruct (StructuralProgram.inner _ _ _ _ _). rewrite E. fold (useField c b).
 destruct (useField c b) eqn:X;[|reflexivity]. apply inside_iff in X as [_ [_ [_ [_ H]]]].
 exfalso. exact (PageSplice.separate B H).
Qed.
Require TableDocument GridReopen ReopenIntent.
Definition wholeGrid w start stop first last_ r :=
 forall g,frame r=Some g ->start<firstPos g ->lastPos g<stop ->
 let value:=deliver w start stop first last_ r in
 value=TableDocument.encode (matrix g) /\
 forall refs,TableDocument.decode refs (map TableDocument.wrap (physical value))=
    Some (TableDocument.content (matrix g)).
Theorem grid_roundtrip w start stop first last_ r :
 wholeGrid w start stop first last_ r.
Proof.
 intros g E L R value. unfold value,deliver. rewrite E.
 assert (X:Nat.ltb start (firstPos g)=true) by now apply le_bool.
 assert (Y:Nat.ltb (lastPos g) stop=true) by now apply le_bool.
 unfold ownsGrid. rewrite X,Y. split;[reflexivity|intro refs;apply TableDocument.standalone].
Qed.
Print Assumptions classified.
Print Assumptions crosses_cell.
Print Assumptions grid_roundtrip.

(* The occurrence belongs to the emitted grant, not just an isolated
   test of the cell encoder. Keep its position through row concatenation,
   delimiter protection, and insertion into the source slice. *)
Require ScopeBoundaries.
Definition contains (wire part:Text):Prop:=exists l r,wire=l++part++r.
Lemma surround left right wire part :
 contains wire part ->contains (left++wire++right) part.
Proof.
 intros [a [b ->]]. exists (left++a),(b++right). now rewrite <-!app_assoc.
Qed.
Lemma protected_wire source l r edges wire :
 contains (isolate source l r edges wire) wire.
Proof.
 destruct wire as [|x xs].
 - exists [],(isolate source l r edges []). reflexivity.
 - cbn [isolate]. do 2 eexists. reflexivity.
Qed.
Lemma through {A:Type} (f:A->Text) before value after :
 flat_map f (before++value::after)=flat_map f before++f value++flat_map f after.
Proof. induction before;[reflexivity|]. cbn [app flat_map]. now rewrite IHbefore,<-app_assoc. Qed.
Definition gridPayload b wire :=
 forall pre row post g,
 visits b=pre++row::post ->frame row=Some g ->
 atStart b<firstPos g -> lastPos g<atStop b ->
 atStart b<atStop b ->verbatim b=false ->
 (* The frame separators of a whole table lie in different blocks. *)
 pos (startRow b)<>endPos b ->
 contains wire (TableDocument.encode (matrix g)) /\
 ReopenIntent.issues (TableDocument.encode (matrix g))=[] /\
 forall refs,TableDocument.decode refs
    (map TableDocument.wrap (physical (TableDocument.encode (matrix g))))=
    Some (TableDocument.content (matrix g)).
Lemma live_grids source start stop l r w b :
 gridPayload b (StructuralProgram.replaceInside source start stop l r (liveGap source l r w b)).
Proof.
 intros pre row post g V G A Z X P Different.
 destruct (grid_roundtrip w (atStart b) (atStop b) (pos (startRow b)) (endPos b) row g G A Z)
    as [W D]. cbv zeta in W,D. rewrite W in D. split;[|exact (conj (GridReopen.no_diagnostic _) D)].
 unfold StructuralProgram.replaceInside,splice. apply surround.
 assert (Owner:ownsRow source l r b=false).
 { unfold ownsRow. destruct (Nat.eqb (pos (startRow b)) (endPos b)) eqn:Q.
   - apply eqb_true in Q. contradiction.
   - rewrite P. destruct (ordinaryRow (startRow b));reflexivity. }
 unfold liveGap. rewrite Owner. assert (H:Nat.eqb (atStart b) (atStop b)=false).
 { destruct (Nat.eqb _ _) eqn:E;[|reflexivity].
   apply eqb_true in E. rewrite E in X. exact (False_rect _ (Bridge.no_cycle X)). }
 rewrite H,P,V. destruct (Nat.eqb (pos (startRow b)) (endPos b)), (frame (startRow b));cbn [andb];rewrite through;
   destruct (protected_wire source l r (spans b) (flat_map
     (perRow w (atStart b) (atStop b) (pos (startRow b)) (endPos b)) pre++
      perRow w (atStart b) (atStop b) (pos (startRow b)) (endPos b) row++
      flat_map (perRow w (atStart b) (atStop b) (pos (startRow b)) (endPos b)) post))
       as [a [z E]];rewrite E;apply surround;apply surround;
       unfold perRow;rewrite W;eexists;exists [];now rewrite ScopeBoundaries.append_nil.
Qed.
Definition gridDelivery source start stop b read wins wire :=
 general b ->
 (exists a z candidate, zone source start stop (firstRaw b) (lastRaw b) (erased b)=(a,z) /\
     ReceiptSelection.member candidate wins /\
     accepted read (context source start stop a z candidate) /\ wire=proposal candidate) \/
 gridPayload b wire.
Theorem selected_grid source start stop w b read wins wire :
 Delivery source start stop w b read wins wire ->
 gridDelivery source start stop b read wins wire.
Proof.
 intros D H. destruct D.
 - exfalso. now apply (H _ H0).
 - exfalso. now apply (H _ H0).
 - left. exists a,z,t. split;[assumption|]. split.
   + subst. apply ReceiptSelection.member_append;right;now left.
   + auto.
 - right. apply live_grids.
Qed.
Print Assumptions selected_grid.
