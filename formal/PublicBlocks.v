(* Public Markdown, including multiline code, linked groups and both
   table representations. Input is the logical iterator observation.
   Arbitrary whitespace widths cannot introduce entity names, ampersands,
   semicolons or the letters of a private transport marker. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Damage Selection Reload ScopeBoundaries PublicProgram PublicClipboard.
Require FenceLexer.

Definition authored r:=units (picture r) (tex r) (data r) (path r) (description r) (caption r) (instances r).

Definition linkedData g:=
 flat_map authored (members g)++if linked g then dest g++title g else [].

Definition blockData b:=match b with
 | Literal s|CellCode s=>s
 | Body _ listMarker _ gs=>listMarker++flat_map linkedData gs end.

Definition fieldData c:=if lead c then flat_map blockData (paragraphs c) else [].

Definition rowData (r:list Field):=flat_map fieldData r.

Definition original b:=match b with
 | Prose _ body=>blockData body
 | Listing lang lines=>lang++flat_map (fun x=>x) lines
 | Table _ _ matrix=>flat_map rowData matrix end.

Definition plainData first past r:=
 let txt:=clipped (raw r) (offset r) first past in
 if isMath r then repeat (mathSource r) (length txt)
 else if isImage r then repeat (alt r) (length txt) else txt.

Definition visibleData b:=
 if literalRow b then literalUnits b else flat_map (plainData (lo b) (hi b)) (pieces b).

(* Reverse insertion on the detached fragment. The prefix is arbitrary
   and can contain previous formula slots, object aliases and table marks.
   A later substitution can grow or shrink by any amount. *)
Theorem html_input rs: forall pre post,
 prepareHtml rs (length pre) (pre++flat_map raw rs++post)=
 pre++flat_map htmlUnits rs++post.
Proof.
 induction rs as [|r rs IH];intros pre post;[reflexivity|].
 cbn [prepareHtml flat_map].
 rewrite <-!app_assoc,(app_assoc pre (raw r)),<-length_app,IH.
 unfold htmlUnits. destruct (isMath r);[|now rewrite <-!app_assoc].
 now rewrite <-app_assoc,write_exact.
Qed.
Definition renderedUnits r:=if isMath r then repeat (mathSource r) (length (raw r)) else raw r.

(* No caller-supplied fence size. After expanding soft breaks, every
   physical line is part of the actual width fold. *)
Require FenceProgram FenceWriter FenceWidth FencedCommand Paste.
