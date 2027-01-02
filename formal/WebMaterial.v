(* Text and HTML are alternatives. After the HTML structure is chosen
   the normalization loop receives no plain spelling or expected length.
   Its only insertion is an explicit list marker in a table cell. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Selection Restriction Damage ScopeBoundaries WebFormulaProgram.
Require OwnerRows SemanticProgram RowIntervals.

Fixpoint recover (xs:list WebRow) (ys:list (list WebUnit)):option (list (list WebUnit)):=
 match xs,ys with
 | [],[]=>Some []
 | h::t,v::rest=>option_map (cons (skipn (length (webStart h)) v)) (recover t rest)
 | _,_=>None end.
Lemma recover_one x:
 skipn (length (webStart x)) (webPresent x)=webMaterial x.
Proof.
 unfold webPresent. rewrite <- (RowIntervals.map_length markerColumn (webStart x)).
 apply OwnerRows.skip.
Qed.
Theorem all_rows xs:
 length (normalizeWebBody xs)=length xs /\
 recover xs (normalizeWebBody xs)=Some (map webMaterial xs).
Proof.
 induction xs;[now split|]. destruct IHxs as [A B].
 cbn [normalizeWebBody length recover map]. now rewrite A,B,recover_one.
Qed.
Theorem one_row before x after:
 skipn (length before) (normalizeWebBody (before++x::after))=
 webPresent x::normalizeWebBody after /\
 (webListed x=false \/ webTable x=false ->webPresent x=webMaterial x).
Proof.
 split;[induction before;[reflexivity|exact IHbefore]|].
 unfold webPresent,webStart,webPrefix. destruct (webListed x),(webTable x);intuition discriminate.
Qed.

(* The table address, list identity, physical order and glyphs all
   come from the observed row. Keep the complete payload of an
   object even when the adjacent unit uses the same glyph. *)
Definition incoming (r:OwnerRows.Presented):=
 let role:=fst r in
 let label:=match SemanticProgram.listing role with Some (_,prefix)=>(true,prefix)|None=>(false,[]) end in
 let inside:=match SemanticProgram.cell role with Some _=>true|None=>false end in
 webRow (fst label) inside (snd label) (snd r).
(* Materialization affects only list metadata inside a cell. A label
   converted to glyphs is no longer a list in the destination. Preserve
   row, column, spans and every unrelated block field. *)
Definition target r :=
 match r with
 | SemanticProgram.structure literal code rule prior link level task hard q indent lang css cell label=>
   match cell,label with
   | Some _,Some _=>SemanticProgram.structure literal code rule prior false level 0 hard
                        q 0 lang css cell None
   | _,_=>r end end.
Definition present (r:OwnerRows.Presented):OwnerRows.Presented :=
 (target (fst r),webPresent (incoming r)).
Definition applied actual:=map present actual.
Definition cells (rs:list OwnerRows.Presented):=map (fun row=>SemanticProgram.cell (fst row)) rs.
Definition labels (rs:list OwnerRows.Presented):=map (fun row=>SemanticProgram.listing (fst row)) rs.
Lemma address r:SemanticProgram.cell (target r)=SemanticProgram.cell r.
Proof. destruct r as [a b c d e f g h i j k l [x|] [y|]];reflexivity. Qed.
Lemma projection rs:
 map (@snd _ _) (applied rs)=normalizeWebBody (map incoming rs).
Proof. induction rs;[reflexivity|]. cbn [applied map normalizeWebBody]. now rewrite <-IHrs. Qed.
Theorem every_cell rs:cells (applied rs)=cells rs.
Proof.
 induction rs as [|r rest IH];[reflexivity|].
 change (SemanticProgram.cell (target (fst r))::cells (applied rest)=
         SemanticProgram.cell (fst r)::cells rest). now rewrite address,IH.
Qed.
Theorem different_cells rs other:cells rs<>cells other ->applied rs<>applied other.
Proof.
 intros D E. apply D. rewrite <-(every_cell rs),<-(every_cell other). now rewrite E.
Qed.
Definition ordinary r:=SemanticProgram.listing (fst (r:OwnerRows.Presented))=None \/
                        SemanticProgram.cell (fst r)=None.
Lemma own_role r:ordinary r->present r=r.
Proof.
 destruct r as [[a b c d e f g h i j k l [x|] [[m label]|]] gs];
 cbn [ordinary fst SemanticProgram.cell SemanticProgram.listing];try reflexivity.
 intros [E|E];discriminate.
Qed.
Fixpoint noNested (rs:list OwnerRows.Presented) :=
 match rs with []=>True|r::rest=>ordinary r /\ noNested rest end.
Theorem restore rs:noNested rs->applied rs=rs.
Proof.
 induction rs as [|r rest IH];[reflexivity|].
 intros [H T]. change (present r::applied rest=r::rest). now rewrite (own_role _ H),(IH T).
Qed.
Definition preserved actual:=
 length (applied actual)=length actual /\
 cells (applied actual)=cells actual /\
 (forall other,cells actual<>cells other ->applied actual<>applied other) /\
 (noNested actual->applied actual=actual) /\
 recover (map incoming actual) (map (@snd _ _) (applied actual))=Some (map (fun r=>snd r) actual) /\
 forall pre r post,actual=pre++r::post ->
 skipn (length pre) (applied actual)=present r::applied post /\
 (ordinary r->present r=r).
Theorem intact actual:preserved actual.
Proof.
 split;[apply RowIntervals.map_length|]. split;[apply every_cell|].
 split;[apply different_cells|]. split;[apply restore|]. split.
 - rewrite projection,(proj2 (all_rows _)). f_equal. induction actual;[reflexivity|].
   cbn [map]. now rewrite IHactual.
 - intros pre r post E. subst actual. split;[|apply own_role].
   unfold applied. rewrite RowIntervals.map_join. rewrite <- (RowIntervals.map_length present pre).
   apply OwnerRows.skip.
Qed.
Print Assumptions intact.

(* The selection rule is total. Compare both the ordered frame sequence
   and the row signatures. A bad intermediate wire selects the original
   typed fragment instead of its text flavor. *)
Require SemanticProjection StructuralRoute.
Definition extent (grid:WebTable):=
 (WebHeight grid,WebWidth grid,map SemanticProjection.signature (WebBody grid)).
Definition shape pure xs:=
 (map (StructuralRoute.visibleGrid pure) (map WebDescriptor xs),map extent xs).
Lemma same_rows xs:forall ys,sameTables xs ys=true ->map extent xs=map extent ys.
Proof.
 induction xs as [|x xs IH];intros [|y ys] H;try reflexivity;try discriminate.
 cbn [sameTables] in H. apply andb_iff in H as [[A B]%andb_iff [D T]%andb_iff].
 apply eqb_true in A,B. apply SemanticProjection.all_rows in D as [D _].
 cbn [map]. unfold extent at 1 2. rewrite A,B,D. f_equal. now apply IH.
Qed.
Theorem selected_exact pure expected candidate :
 shape pure (selectedTables pure expected candidate)=shape pure expected.
Proof.
 unfold selectedTables. destruct (keepsTables _ _ _) eqn:H;[|reflexivity].
 apply andb_iff in H as [G S]. apply StructuralRoute.grid_keys in G.
 unfold shape. now rewrite G,(same_rows _ _ S).
Qed.
Theorem no_flattening pure first more candidate :
 selectedTables pure (first::more) candidate<>[].
Proof.
 pose proof (selected_exact pure (first::more) candidate) as E.
 intro D. rewrite D in E. discriminate.
Qed.
Print Assumptions selected_exact.
Print Assumptions no_flattening.

(* A candidate can acquire extra prose from its destination, but it
   may not acquire, lose or reorder a list item or a literal source row.
   The two alternatives are decided by the same document comparison. *)
Definition marks xs:=map SemanticProjection.signature (markedRows xs).
Lemma kept_roles xs ys:
 keepsRoles xs ys=true ->marks xs=marks ys.
Proof.
 unfold keepsRoles,marks. destruct (markedRows xs), (markedRows ys);
   try discriminate;try reflexivity. intro Q. now apply SemanticProjection.all_rows in Q as [E _].
Qed.
Definition shapeAndRoles pure tables rows:=(shape pure tables,marks rows).
Theorem selected_structure pure source projected xs ys :
 let '(out,resultRows):=projectIncoming pure source projected xs ys in
 shapeAndRoles pure out resultRows=shapeAndRoles pure source xs.
Proof.
 unfold projectIncoming. destruct (andb _ _) eqn:B;[|reflexivity].
 apply andb_iff in B as [T H].
 pose proof (selected_exact pure source projected) as E.
 unfold selectedTables in E. rewrite T in E.
 unfold shapeAndRoles. now rewrite E,(kept_roles _ _ H).
Qed.
Theorem refusal_preserves_owners pure source projected xs ys:
 shapeAndRoles pure projected ys<>shapeAndRoles pure source xs ->
 projectIncoming pure source projected xs ys=(source,xs).
Proof.
 intro D. pose proof (selected_structure pure source projected xs ys) as E.
 unfold projectIncoming in *. destruct (andb _ _);[contradiction|reflexivity].
Qed.
Print Assumptions selected_structure.
Print Assumptions refusal_preserves_owners.
