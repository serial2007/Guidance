(* The payload is interpreted before it is encoded. The destination
   reader consumes the two surviving pieces of the previous version
   separately, so a lost table cannot define its own expected result. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Native NativeEdit Rendering StringEditor
 Rank Balance Selection Restriction Damage ScopeBoundaries OwnerSurface.
Require IntentTape IntentTransfer InlineOwners OwnerSequence AuthorityTrace
 CapturedRows SemanticProjection StructuralRoute TableDocument RowIntervals
 SemanticProgram ClipboardOrigin FragmentState.
Definition detached refs text :=
 match OwnerSequence.decode refs text with
 | OwnerSequence.Done ds=>Some ds
 | _=>None end.
Definition plan refs x old :=
 let lo:=IntentTransfer.lo x in let hi:=IntentTransfer.hi x in
 let l:=firstn lo old in let r:=skipn hi old in
 match detached refs l,detached refs r with
 | Some before,Some after=>Some (before,after)
 | _,_=>None end.
Definition material p mode t ds :=
 let d:=page t ds in
 IntentTape.image mode (SemanticProjection.surface
   (CapturedRows.capture (AuthorityTrace.attributes d) mode p (AuthorityTrace.rows d))
   (AuthorityTrace.tables d)).
Definition desired refs p mode t x old :=
 match plan refs x old with
 | Some (pre,post)=>Some (material p mode t (pre++InlineOwners.content (IntentTransfer.incoming x)++post))
 | None=>None end.
Definition framesOf mode ds:=map (StructuralRoute.visibleGrid mode) (flat_map frame ds).
Lemma grid_order mode xs ys:
 framesOf mode (xs++ys)=framesOf mode xs++framesOf mode ys.
Proof. unfold framesOf. now rewrite flat_join,RowIntervals.map_join. Qed.
Lemma frame_image p mode t ds:IntentTape.frames (material p mode t ds)=framesOf mode ds.
Proof. reflexivity. Qed.

Fixpoint headers (xs:list IntentTape.Unit) :=
 match xs with []=>[] |IntentTape.Start r::tail=>r::headers tail
 | IntentTape.Glyph _ _ _::tail=>headers tail end.
Lemma glyphs_class r text :forall fs tail,
 headers (IntentTape.glyphs r text fs++tail)=headers tail.
Proof.
 induction text as [|x t IH];intros [|f fs] tail;try reflexivity;
    cbn [IntentTape.glyphs app headers];apply IH.
Qed.
Definition roles (xs:list OwnerSurface.Row) :=map (@fst _ _) xs.
Lemma captured_roles p mode t rows :forall pre,
 headers (IntentTape.tape (IntentTape.image mode
  (SemanticProjection.surface
     (CapturedRows.capture (dict t (pre++rows)) mode p (number (length pre) rows)) [])))=roles rows.
Proof.
 induction rows as [|[r gs] rest IH];intro pre;[reflexivity|].
 unfold IntentTape.image,roles. cbn [number CapturedRows.capture SemanticProjection.contents
  flat_map IntentTape.tape IntentTape.line SemanticProjection.signature
  CapturedRows.selectedRow SemanticProgram.shape app headers map fst].
 rewrite glyphs_class. unfold dict at 1. cbn [CapturedRows.roleOf paragraph FragmentState.paragraph].
 rewrite at_index. f_equal.
 specialize (IH (pre++[(r,gs)])). rewrite length_app,comm,<-app_assoc in IH. exact IH.
Qed.
Theorem material_roles p mode t ds:
 headers (IntentTape.tape (material p mode t ds))=roles (layout t ds).
Proof. exact (captured_roles _ _ _ _ []). Qed.
Definition delivered refs p mode t x old result :=
 exists pre post,plan refs x old=Some (pre,post) /\
 let middle:=InlineOwners.content (IntentTransfer.incoming x) in
 let all:=pre++middle++post in
 result=material p mode t all /\
 headers (IntentTape.tape result)=roles (layout t all) /\
 IntentTape.frames result=framesOf mode pre++framesOf mode middle++framesOf mode post /\
 (forall left g right,middle=left++OwnerSequence.Table g::right ->
    exists l r, IntentTape.frames result=l++framesOf mode [OwnerSequence.Table g]++r /\
                framesOf mode [OwnerSequence.Table g]<>[]).
Theorem exact_paste refs p mode t x old result :
 desired refs p mode t x old=Some result ->
 delivered refs p mode t x old result.
Proof.
 unfold desired. destruct (plan _ _ _) as [[pre post]|] eqn:E;[|discriminate].
 injection 1 as <-. exists pre,post. split;[exact E|]. cbv zeta.
 split;[reflexivity|]. split;[apply material_roles|].
 rewrite frame_image,!grid_order. split;[reflexivity|].
 intros l g r H. rewrite H,grid_order. exists (framesOf mode pre++framesOf mode l),
     (framesOf mode r++framesOf mode post). split;[|discriminate].
 rewrite <-!app_assoc. change (framesOf mode (OwnerSequence.Table g::r))
   with (framesOf mode ([OwnerSequence.Table g]++r)). rewrite grid_order,<-app_assoc. reflexivity.
Qed.
Print Assumptions exact_paste.

Require OwnerPublication WebFormulaProgram WebMaterial GridReopen ReopenIntent.
(* A whole typed replacement with surviving owners needs no predicate
   comparing its output with the result of reopening. The two edge
   equations mention the old raw root only. *)
Definition seams x old pre post :=
 firstn (IntentTransfer.lo x) old=InlineOwners.wire pre /\
 skipn (IntentTransfer.hi x) old=InlineOwners.wire post /\
 InlineOwners.wire pre++IntentTransfer.edge (IntentTransfer.before x)=OwnerPublication.leftEdge pre /\
 IntentTransfer.edge (IntentTransfer.after x)++InlineOwners.wire post=OwnerPublication.rightEdge post.
Lemma compose pre mid post :
 InlineOwners.content (pre++mid++post)=InlineOwners.content pre++
     InlineOwners.content mid++InlineOwners.content post.
Proof. unfold InlineOwners.content. now rewrite !RowIntervals.map_join. Qed.
Theorem constructive refs p mode t x old pre post :
 IntentTransfer.incoming x<>[] -> seams x old pre post ->
 let all:=pre++IntentTransfer.incoming x++post in
 let wire:=IntentTransfer.fresh x old in
 wire=InlineOwners.wire all /\
 OwnerSequence.decode refs wire=OwnerSequence.Done (InlineOwners.content all) /\
 desired refs p mode t x old=Some (material p mode t (InlineOwners.content all)) /\
 delivered refs p mode t x old (material p mode t (InlineOwners.content all)).
Proof.
 intros N [L [R [A B]]] all wire.
 assert (W:wire=InlineOwners.wire all).
 { unfold all,wire,IntentTransfer.fresh,IntentTransfer.payload.
   rewrite L,R,OwnerPublication.assembled by exact N. rewrite <-!app_assoc.
   now rewrite (app_assoc (InlineOwners.wire pre) (IntentTransfer.edge (IntentTransfer.before x))),A,B. }
 split;[exact W|]. split;[rewrite W;apply InlineOwners.any_sequence|].
 assert (D:desired refs p mode t x old=Some (material p mode t (InlineOwners.content all))).
 { unfold desired,plan,detached,all. now rewrite L,R,!InlineOwners.any_sequence,compose. }
 split;[exact D|now apply exact_paste].
Qed.

(* Grid evidence begins with an incoming typed entry, never with an
   existentially chosen table that happened to survive in the output. *)
Definition observeTable p mode t g :=
 let grid:=TableDocument.content g in let entry:=OwnerSequence.Table grid in
 let d:=page t [entry] in
 WebFormulaProgram.webTableValue
   (StructuralProgram.grid (length (TableDocument.matrix grid)) (length (TableDocument.align grid)) (map alignment (TableDocument.align grid)) [])
   (length (TableDocument.matrix grid)) (length (TableDocument.align grid))
   (CapturedRows.capture (AuthorityTrace.attributes d) mode p (AuthorityTrace.rows d)).
Definition observations p mode t entries :=
 flat_map (fun entry=>match entry with
 | InlineOwners.Matrix g _=>[observeTable p mode t g]
 | _=>[] end) entries.
Definition projectedInput p mode t x :=
 let d:=page t (InlineOwners.content (IntentTransfer.incoming x)) in
 CapturedRows.capture (AuthorityTrace.attributes d) mode p (AuthorityTrace.rows d).
Definition transfer p mode t x :=
 let input:=observations p mode t (IntentTransfer.incoming x) in
 let initial:=projectedInput p mode t x in
 forall candidate other,
 let selected:=WebFormulaProgram.projectIncoming mode input candidate initial other in
 WebMaterial.shapeAndRoles mode (fst selected) (snd selected)=
    WebMaterial.shapeAndRoles mode input initial /\
 (WebMaterial.shapeAndRoles mode candidate other<>WebMaterial.shapeAndRoles mode input initial ->
    selected=(input,initial)).
Theorem transfer_total p mode t x:transfer p mode t x.
Proof.
 unfold transfer. cbv zeta. intros candidate other.
 split;[|apply WebMaterial.refusal_preserves_owners].
 pose proof (WebMaterial.selected_structure mode (observations p mode t (IntentTransfer.incoming x)) candidate (projectedInput p mode t x) other) as H.
 now destruct (WebFormulaProgram.projectIncoming _ _ _ _ _).
Qed.
Definition gridResult p mode t x result :=
 transfer p mode t x /\
 forall l g units r, IntentTransfer.incoming x=l++InlineOwners.Matrix g units::r ->
  ReopenIntent.issues (TableDocument.encode g)=[] /\
  (forall candidate,
   let input:=observations p mode t (IntentTransfer.incoming x) in
   let chosen:=WebFormulaProgram.selectedTables mode input candidate in
   chosen<>[] /\ WebMaterial.shape mode chosen=WebMaterial.shape mode input) /\
  (exists pre post,IntentTape.frames result=pre++
    StructuralRoute.visibleGrid mode (WebFormulaProgram.WebDescriptor (observeTable p mode t g))::post).
Theorem has_grid refs p mode t x old result :
 delivered refs p mode t x old result ->gridResult p mode t x result.
Proof.
 intros [pre [post [P [I [H [G More]]]]]]. split;[apply transfer_total|].
 intros l g units r E.
 split;[apply GridReopen.no_diagnostic|]. split.
 - intro candidate. cbv zeta. split;[|apply WebMaterial.selected_exact].
   rewrite E. unfold observations. rewrite flat_join. cbn [flat_map].
   destruct (flat_map _ l);apply WebMaterial.no_flattening.
 - rewrite E in G. unfold InlineOwners.content in G.
   rewrite !RowIntervals.map_join in G. cbn [map InlineOwners.part OwnerSequence.logical] in G.
   rewrite grid_order in G. rewrite G.
   exists (framesOf mode pre++framesOf mode (InlineOwners.content l)),
          (framesOf mode (InlineOwners.content r)++framesOf mode post).
   unfold InlineOwners.content. rewrite <-!app_assoc. reflexivity.
Qed.
Print Assumptions constructive.
Print Assumptions has_grid.
