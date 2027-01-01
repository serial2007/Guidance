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
Definition applied actual:=normalizeWebBody (map incoming actual).
Definition preserved actual:=
 length (applied actual)=length actual /\
 recover (map incoming actual) (applied actual)=Some (map (fun r=>snd r) actual) /\
 forall pre r post,actual=pre++r::post ->
 skipn (length pre) (applied actual)=webPresent (incoming r)::applied post /\
 (SemanticProgram.cell (fst r)=None \/ SemanticProgram.listing (fst r)=None ->
      webPresent (incoming r)=snd r).
Theorem intact actual:preserved actual.
Proof.
 unfold preserved,applied. destruct (all_rows (map incoming actual)) as [N R].
 rewrite RowIntervals.map_length in N. split;[exact N|].
 split.
 - rewrite R. f_equal. clear N R. induction actual;[reflexivity|]. cbn [map]. now rewrite IHactual.
 - intros pre r post E. subst actual. rewrite RowIntervals.map_join.
   cbn [map]. rewrite <- (RowIntervals.map_length incoming pre).
   destruct (one_row (map incoming pre) (incoming r) (map incoming post)) as [A B].
   split;[exact A|]. intro C.
   assert (H:webListed (incoming r)=false \/ webTable (incoming r)=false).
   { unfold incoming. destruct C as [K|K];rewrite K;[right|left];reflexivity. }
   rewrite (B H). reflexivity.
Qed.
Print Assumptions intact.
