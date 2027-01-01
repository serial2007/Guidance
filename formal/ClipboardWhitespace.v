(* Compare the complete UTF-16 payload. The whitespace-blind alphabet
   in PublicClipboard.observe is intentionally not used anywhere here. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Bridge Selection Restriction Damage ScopeBoundaries RetainedRows PublicProgram.
Require PublicSelection PublicTransfer ClipboardRoundTrip ClipboardTransferProgram
 SourceMarkup RowIntervals InlineScope.

Lemma one_row x end_ :
 flat_map exposed (PublicSelection.asRow (CellCode x) end_ false)=x++boundary end_ false.
Proof.
 cbn [PublicSelection.asRow PublicSelection.rowParts app flat_map exposed literalRow
     literalUnits partText plain lo hi pieces isMath isImage raw offset sep tab].
 rewrite PublicSelection.entire. rewrite !append_nil. now destruct end_;cbn [boundary];rewrite !append_nil.
Qed.
Theorem every_row xs :
 flat_map exposed (PublicSelection.listing xs false)=joined 10 xs.
Proof.
 induction xs as [|x xs IH];[reflexivity|]. cbn [PublicSelection.listing joined].
 rewrite flat_join,one_row,IH. destruct xs;cbn [boundary app];now rewrite <-app_assoc || now rewrite append_nil.
Qed.

Fixpoint physicalLines (xs:list Text):Prop:=
 match xs with []=>True |x::t=>RetainedRows.plain x=true /\ physicalLines t end.
Theorem reparse xs :xs<>[] ->physicalLines xs ->physical (joined 10 xs)=xs.
Proof.
 induction xs as [|x t IH];intros N H;[contradiction|].
 destruct H as [P L]. cbn [joined]. destruct t as [|h t].
 - rewrite append_nil. now apply just_one.
 - rewrite line_break;[rewrite IH;[reflexivity|discriminate|exact L]|exact P].
Qed.

Definition shared xs:=joined LF xs.
Definition forwarded lang xs:=
 PublicProgram.plainText false (PublicSelection.exposedRows false [Listing lang xs]).
Definition markup xs:=SourceMarkup.entities (ClipboardRoundTrip.htmlText (shared xs)).
Definition cutMarkdown lang xs:=
 let n:=length (outer lang xs++labelToken lang++[LF]) in
 selected (render (Listing lang xs)) n (length (shared xs)).
Theorem exact_flavors lang xs :
 forwarded lang xs=map newline (shared xs) /\
 markup xs=shared xs /\ cutMarkdown lang xs=shared xs.
Proof.
 unfold forwarded,plainText,markup,cutMarkdown,shared.
 cbn [PublicSelection.exposedRows PublicSelection.lines].
 rewrite append_nil,every_row,ClipboardRoundTrip.literal_text. split;[reflexivity|].
 split;[reflexivity|].
 change (selected (outer lang xs++labelToken lang++[LF]++joined LF xs++[LF]++outer lang xs)
       (length (outer lang xs++labelToken lang ++[LF])) (length (joined LF xs))=joined LF xs).
 rewrite (app_assoc (labelToken lang) [LF]),
         (app_assoc (outer lang xs) (labelToken lang++[LF])). apply copy_exact.
Qed.

Lemma normalized_line s :
 SourceLex.any (Nat.eqb lineSep) s=false ->map newline s=s.
Proof.
 induction s as [|a t IH];[reflexivity|]. cbn [SourceLex.any map].
 destruct (Nat.eqb lineSep a) eqn:E;[discriminate|]. intro H.
 rewrite IH by exact H. unfold newline.
 destruct (Nat.eqb a lineSep) eqn:F;[apply eqb_true in F;subst;discriminate|reflexivity].
Qed.
Theorem exact_rows lang xs :
 xs<>[] ->physicalLines xs -> SourceLex.any (Nat.eqb lineSep) (shared xs)=false ->
 physical (forwarded lang xs)=xs /\ physical (markup xs)=xs /\ physical (cutMarkdown lang xs)=xs.
Proof.
 intros N P F. destruct (exact_flavors lang xs) as [T [H M]].
 rewrite T,H,M,normalized_line by assumption. unfold shared. now rewrite reparse.
Qed.
Theorem no_padding lang xs before after c extra :
 shared xs=before++after ->
 let added:=before++c::extra++after in
 markup xs<>added /\ cutMarkdown lang xs<>added /\
 (SourceLex.any (Nat.eqb lineSep) (shared xs)=false ->forwarded lang xs<>added).
Proof.
 intros S added. destruct (exact_flavors lang xs) as [T [H M]].
 assert (D:shared xs<>added).
 { unfold added. rewrite S. intro E. apply (f_equal (@length _)) in E.
   rewrite !length_app in E. cbn [length] in E. rewrite length_app,<-plus_n_Sm in E.
   assert (P:length before+length after<=length before+(length extra+length after)).
   { apply plus_both;[constructor|rewrite comm;apply plus_left]. }
   rewrite E in P. exact (no_cycle P). }
 rewrite H,M,T. split;[exact D|]. split;[exact D|].
 intro F. now rewrite normalized_line.
Qed.
Print Assumptions exact_flavors.
Print Assumptions exact_rows.
Print Assumptions no_padding.

(* The packet proof uses the literal structural separators from the
   selection. HTML here is the logical input to the serializer. The
   entity decoder above is applied to its exact, once-escaped payload. *)
Definition codeSelection lang xs name:=
 PublicTransfer.selection false [Listing lang xs] name.
Definition richCopy:=PublicTransfer.request false true false false false false.
Lemma listing_not_error xs ending :
 SourceLex.any literalRow (PublicSelection.listing xs ending)=false.
Proof.
 induction xs as [|h t IH];[reflexivity|].
 cbn [PublicSelection.listing PublicSelection.asRow PublicSelection.rowParts
      app SourceLex.any literalRow orb]. exact IH.
Qed.
Lemma html_lines xs :
 flat_map htmlUnits (flat_map PublicSelection.visiblePiece (PublicSelection.listing xs false))=
 shared xs.
Proof.
 unfold shared. induction xs as [|h t IH];[reflexivity|].
 cbn [PublicSelection.listing joined]. rewrite !flat_join,IH.
 destruct t;cbn [PublicSelection.asRow PublicSelection.rowParts PublicSelection.visiblePiece
         flat_map pieces literalRow sep tab htmlUnits raw isMath boundary app];
     rewrite ?append_nil.
 - cbn [joined]. now rewrite append_nil.
 - rewrite <-app_assoc. reflexivity.
Qed.
Theorem exact_packet lang xs name private rich :
 let doc:=codeSelection lang xs name in
 let send:=PublicTransfer.packet doc richCopy private rich in
 send Plain=Some (map newline (shared xs)) /\
 send Html=Some (shared xs) /\
 send Markdown=Some (map newline (render (Listing lang xs))).
Proof.
 intros doc send. assert (A:SourceLex.any literalRow (PublicTransfer.slices doc)=false).
 { unfold PublicTransfer.slices,doc,codeSelection.
   cbn [PublicTransfer.blocks PublicSelection.exposedRows PublicSelection.lines].
   rewrite append_nil. apply listing_not_error. }
 assert (H:PublicTransfer.rendered doc=shared xs).
 { rewrite PublicTransfer.detached_data. unfold PublicTransfer.fragment,PublicTransfer.slices,doc,codeSelection.
   cbn [PublicTransfer.blocks PublicSelection.exposedRows PublicSelection.lines].
   rewrite append_nil. apply html_lines. }
 assert (P:PublicTransfer.asText doc=map newline (shared xs)).
 { exact (proj1 (exact_flavors lang xs)). }
 unfold send,PublicTransfer.packet. rewrite A,H,P.
 cbn [doc codeSelection richCopy PublicTransfer.generatedPage PublicTransfer.rich PublicTransfer.singleImage
   PublicTransfer.singleFormula PublicTransfer.imageOnly PublicTransfer.blocks Clipboard.nativeClipboard
   Kernel.copySource labelsOnly Paths.html Paths.plain Paths.md export map joined app orb andb negb].
 now rewrite append_nil.
Qed.
Print Assumptions exact_packet.
