(* Public Markdown, including multiline code, linked groups and both
   table representations. Input is the logical iterator observation.
   Arbitrary whitespace widths cannot introduce entity names, ampersands,
   semicolons or the letters of a private transport marker. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Damage Selection Reload ScopeBoundaries PublicProgram PublicClipboard.
Require FenceLexer.
Lemma trim_sound b i d first size s :
 observe (emphasis b i d first size s)=observe s.
Proof.
 unfold emphasis. cbn zeta. destruct (orb _ _);[reflexivity|].
 assert (A:forall n,observe (FenceLexer.copies n 42)=[]) by
   (intro n;apply (visible []),repeated;unfold syntax;intuition).
 rewrite !observe_app,A. destruct d;cbn [app];
 try change (observe (firstn first s) ++ observe (selected s first size) ++ observe (skipn (first+size) s)=observe s);
 rewrite <-!observe_app,<-(concat_skipn s first size),take_drop;reflexivity.
Qed.
Lemma all_data {A} (f g:A->Text) l :
 (forall x,observe (f x)=observe (g x)) ->
 observe (flat_map f l)=observe (flat_map g l).
Proof.
 intro E. induction l;[reflexivity|]. cbn [flat_map]. now rewrite !observe_app,E,IHl.
Qed.
Lemma separators {A} c (f:A->Text) xs :
 syntax c -> observe (joined c (map f xs))=observe (flat_map f xs).
Proof.
 intro S. induction xs as [|x xs IH];[reflexivity|]. cbn [joined flat_map map].
 rewrite !observe_app. f_equal. destruct xs;[reflexivity|].
 change (observe ([c]++joined c (map f (a::xs)))=observe (flat_map f (a::xs))).
 rewrite observe_app,IH,(visible _ _ (mark _ S)). reflexivity.
Qed.
Lemma joined_raw c xs : syntax c -> observe (joined c xs)=observe (flat_map (fun x=>x) xs).
Proof.
 intro S. pose proof (separators c (fun x=>x) xs S) as L.
 assert (E:map (fun x=>x) xs=xs) by (clear;induction xs;cbn;congruence). now rewrite E in L.
Qed.
Definition authored r:=units (picture r) (tex r) (data r) (path r) (description r) (caption r) (instances r).
Lemma span_data r:observe (formatted r)=observe (authored r).
Proof.
 unfold formatted,authored. cbn zeta.
 destruct (picture r);[|rewrite trim_sound];apply all_runs.
Qed.
Definition linkedData g:=
 flat_map authored (members g)++if linked g then dest g++title g else [].
Lemma group_data g:observe (grouped g)=observe (linkedData g).
Proof.
 unfold grouped,linkedData. cbn zeta.
 pose proof (all_data formatted authored (members g) span_data) as H.
 destruct (linked g);[rewrite link_exact,!observe_app,H|rewrite append_nil,H];reflexivity.
Qed.
Definition blockData b:=match b with
 | Literal s|CellCode s=>s
 | Body _ listMarker _ gs=>listMarker++flat_map linkedData gs end.
Lemma block_data b:observe (fieldBlock b)=observe (blockData b).
Proof.
 destruct b as [s|s|n m rule gs];[reflexivity|apply visible,raw_code|].
 cbn [fieldBlock blockData contents].
 assert (Q:forall t,observe (divider rule t)=[]) by
   (intro t;unfold divider;destruct rule,(SourceLex.isEmpty t);reflexivity).
 assert (H:observe (heading n)=[]).
 { destruct n;[reflexivity|]. unfold heading. rewrite observe_app,
    (visible _ _ (repeated 35 (S n) ltac:(unfold syntax;intuition))). reflexivity. }
 unfold contents. cbv zeta. rewrite !observe_app,Q,H,(all_data grouped linkedData gs group_data). reflexivity.
Qed.
Definition fieldData c:=if lead c then flat_map blockData (paragraphs c) else [].
Lemma field_data c:observe (cell c)=observe (fieldData c).
Proof.
 unfold cell,fieldData. destruct (lead c);[|reflexivity].
 rewrite separators by (unfold syntax;intuition). apply all_data,block_data.
Qed.
Lemma column_data c:observe (padded c)=observe (fieldData c).
Proof.
 unfold padded. change (observe (FenceLexer.copies (before c) 32++cell c++
   FenceLexer.copies (after c) 32++32::[124])=observe (fieldData c)).
 assert (A:forall n,observe (FenceLexer.copies n 32)=[]) by
   (intro n;apply (visible []),repeated;unfold syntax;intuition).
 rewrite !observe_app,!A,field_data. cbn [app]. apply append_nil.
Qed.
Definition rowData (r:list Field):=flat_map fieldData r.
Lemma row_data p r:observe (rowText p r)=observe (rowData r).
Proof.
 unfold rowText,rowData. destruct p.
 - change (observe (flat_map padded r)=observe (flat_map fieldData r)). apply all_data,column_data.
 - rewrite separators by (unfold syntax;intuition). apply all_data,field_data.
Qed.
Lemma ruler_data ws :observe (flat_map bar ws)=[].
Proof.
 induction ws as [|[[w l] r] t IH];[reflexivity|]. cbn [flat_map].
 rewrite observe_app,IH,append_nil. unfold bar.
 assert (A:observe (FenceLexer.copies w 45)=[]) by (apply (visible []),repeated;unfold syntax;intuition).
 destruct l,r;cbn [observe];rewrite observe_app,A;reflexivity.
Qed.
Lemma table_data p ws matrix :
 observe (grid p ws matrix)=observe (flat_map rowData matrix).
Proof.
 destruct matrix as [|h t];[reflexivity|]. cbn [grid flat_map].
 rewrite joined_raw by (unfold syntax;intuition).
 cbn [flat_map]. rewrite !observe_app,row_data. f_equal.
 assert (E:forall xs,flat_map (fun x=>x) (map (rowText p) xs)=flat_map (rowText p) xs)
   by (induction xs;cbn;congruence).
 destruct p.
 - cbn [app flat_map]. rewrite E. change (observe (flat_map bar ws++flat_map (rowText true) t)=observe (flat_map rowData t)). rewrite observe_app,ruler_data. cbn [app]. apply all_data,row_data.
 - cbn [app]. rewrite E. apply all_data,row_data.
Qed.
Definition original b:=match b with
 | Prose _ body=>blockData body
 | Listing lang lines=>lang++flat_map (fun x=>x) lines
 | Table _ _ matrix=>flat_map rowData matrix end.
Lemma block_render b:observe (render b)=observe (original b).
Proof.
 destruct b as [d f|lang lines|p ws matrix];cbn [original render];[| |apply table_data].
 - rewrite observe_app,block_data. assert (Q:observe (repeat (62::[32]) d)=[]).
   { induction d;[reflexivity|]. cbn [repeat]. rewrite observe_app,IHd. reflexivity. }
   now rewrite Q.
 - set (f:=outer lang lines).
   assert (Q:observe f=[]) by (unfold f,outer;apply (visible []),repeated;unfold syntax;destruct (wave lang);intuition).
   assert (L:observe (labelToken lang)=observe lang).
   { unfold labelToken. destruct (andb _ _);reflexivity. }
   change (observe (f++labelToken lang++[10]++joined 10 lines++[10]++f)=observe (lang++flat_map (fun x=>x) lines)).
   rewrite !observe_app,Q,L,joined_raw by (unfold syntax;intuition).
   cbn [observe app]. change (authoredUnit 10) with false. cbn [app]. now rewrite append_nil.
Qed.
Lemma normalize new old s:authoredUnit old=false -> authoredUnit new=false ->
 observe (map (fun c=>if Nat.eqb c old then new else c) s)=observe s.
Proof.
 intros A B. induction s as [|x s IH];[reflexivity|].
 cbn [map observe]. rewrite IH. destruct (Nat.eqb x old) eqn:E;[|reflexivity].
 apply eqb_true in E. now rewrite E,A,B.
Qed.
Theorem all_blocks bs:
 observe (export bs)=observe (flat_map original bs).
Proof.
 unfold export,newline. rewrite normalize by reflexivity.
 rewrite separators by (unfold syntax;intuition). apply all_data,block_render.
Qed.
Definition plainData first past r:=
 let txt:=clipped (raw r) (offset r) first past in
 if isMath r then repeat (mathSource r) (length txt)
 else if isImage r then repeat (alt r) (length txt) else txt.
Lemma exact_piece first past r :
 projects (plainData first past r) (partText first past r).
Proof.
 unfold plainData,partText,plain. destruct (isMath r);[apply repeated_data,raw_tex|].
 destruct (isImage r);constructor.
Qed.
Definition visibleData b:=
 if literalRow b then literalUnits b else flat_map (plainData (lo b) (hi b)) (pieces b).
Lemma slice_data b: observe (exposed b)=observe (visibleData b).
Proof.
 unfold exposed,visibleData. rewrite observe_app,(visible _ _ (grid_plain _ _)). change (observe []) with ([]:Text). rewrite append_nil.
 destruct (literalRow b);[reflexivity|]. apply all_data. intro r. apply visible,exact_piece.
Qed.
Lemma chop_end s:observe (chop s)=observe s.
Proof.
 induction s as [|x s IH];[reflexivity|].
 destruct s as [|y t];[cbn [chop];destruct (Nat.eqb x 10) eqn:E;[apply eqb_true in E;now subst|reflexivity]|].
 change (observe (x::chop (y::t))=observe (x::y::t)).
 change ((if authoredUnit x then x::observe (chop (y::t)) else observe (chop (y::t)))=
     (if authoredUnit x then x::observe (y::t) else observe (y::t))).
 now rewrite IH.
Qed.
Theorem all_plain rect slices:
 observe (plainText rect slices)=observe (flat_map visibleData slices).
Proof.
 unfold plainText,newline. cbv zeta. rewrite normalize by reflexivity. destruct rect;[rewrite chop_end|];apply all_data,slice_data.
Qed.
Theorem no_actions rich single math:labelsOnly true rich single math=true.
Proof. reflexivity. Qed.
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
Theorem html_data rs pre post:
 observe (prepareHtml rs (length pre) (pre++flat_map raw rs++post))=
 observe (pre++flat_map renderedUnits rs++post).
Proof.
 rewrite html_input,!observe_app. f_equal. f_equal. apply all_data. intro r.
 unfold htmlUnits,renderedUnits. destruct (isMath r);[|reflexivity].
 unfold publicObject,lineBreak. rewrite normalize by reflexivity. apply visible,repeated_data,raw_tex.
Qed.
Print Assumptions all_blocks.
Print Assumptions all_plain.
Print Assumptions html_input.
Print Assumptions html_data.


(* No caller-supplied fence size. After expanding soft breaks, every
   physical line is part of the actual width fold. *)
Require FenceProgram FenceWriter FenceWidth FencedCommand Paste.
Theorem outer_is_minimal lang rows :
 let family:=wave lang in let lines:=map FenceProgram.rowText rows in
 let size:=FenceWriter.measureWidth family 3 rows in
 size=3+Paste.widthFor family 0 lines /\
 (forall extra, ahead Rendering.boundary (EditRender.mark family extra true) lines=false <->
                Nat.leb (size-3) extra=true).
Proof.
 intros family lines size.
 assert (W:size=3+Paste.widthFor family 0 lines).
 { unfold size,lines. rewrite FencedCommand.measured_width. apply FenceWidth.native_minimum. }
 split;[exact W|]. rewrite W. intro n.
 rewrite FenceWidth.least_safe_payload. now rewrite sub_plus.
Qed.
Print Assumptions outer_is_minimal.
