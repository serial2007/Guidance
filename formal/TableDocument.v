(* A canonical, rectangular Markdown table, with explicit observations
   of padding. Neither the arity nor the padding is a decoder argument. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Selection Restriction Damage ScopeBoundaries SourceLex SourceBlocks ContainerProgram
 MathProgram MathScope FenceLexer TableWire.
Require TablePayload PublicProgram RetainedRows SpanRow RowIntervals RawSource
 CellFieldProgram ImageTarget.
Require ClipboardWhitespace.
Record Cell:=cell { value:TablePayload.Field; before:nat; after:nat }.
Definition Line:=list Cell.
Definition field c:=TablePayload.encode (value c).
Definition padded c:=pad (before c) (after c) (field c).
Definition shape c:=slot (field c) (before c) (after c).
Definition rowText (xs:Line):=PublicProgram.rowText true (map shape xs).
Definition rows (xs:list Line):=map rowText xs.
Definition render specs head data:=
 PublicProgram.grid true (map measure specs) (map (map shape) (head::data)).
Definition lines specs head data:=rowText head::divider specs::rows data.
Lemma wire specs head data:render specs head data=PublicProgram.joined LF (lines specs head data).
Proof.
 unfold render,PublicProgram.grid,lines,rows. cbn [map]. f_equal. f_equal. f_equal.
 cbn [app]. f_equal.
 change (map (PublicProgram.rowText true) (map (map shape) data)=map rowText data).
 induction data;[reflexivity|]. cbn [map]. now rewrite IHdata.
Qed.
Definition wanted c:=[TablePayload.requested (value c)].
Definition codes xs:=map field xs.
Lemma padded_wire xs:rowText xs=124::packFields (map padded xs).
Proof.
 unfold rowText,PublicProgram.rowText. cbn iota. f_equal.
 induction xs as [|c t IH];[reflexivity|].
 cbn [flat_map map packFields]. unfold shape at 1. rewrite physical_column,IH,<-app_assoc. reflexivity.
Qed.
Lemma row_safe xs:enclosed (map padded xs).
Proof.
 induction xs;[exact I|]. split;[apply inside_pad,TablePayload.single|assumption].
Qed.
Lemma trim_cells xs:map strip (map padded xs)=codes xs.
Proof.
 induction xs;[reflexivity|]. unfold codes in *. cbn [map].
 unfold padded at 1. unfold field at 1. unfold TablePayload.encode at 1. now rewrite authored,IHxs.
Qed.
Theorem read_row xs:xs<>[] ->columnsOf (length xs) (rowText xs)=codes xs.
Proof.
 intro X. rewrite padded_wire, column_positions.
 - apply trim_cells.
 - destruct xs;[contradiction|discriminate].
 - apply RowIntervals.map_length.
 - apply row_safe.
Qed.
Lemma spaces n:RetainedRows.plain (copies n 32)=true.
Proof. induction n;[reflexivity|assumption]. Qed.
Lemma row_plain xs:RetainedRows.plain (rowText xs)=true.
Proof.
 rewrite padded_wire. change (RetainedRows.plain (packFields (map padded xs))=true).
 induction xs;[reflexivity|]. cbn [map packFields].
 apply SpanRow.combine;[|exact IHxs]. unfold padded,pad.
 apply SpanRow.combine;[apply spaces|]. apply SpanRow.combine;[apply TablePayload.single|apply spaces].
Qed.
Lemma divider_plain cs:RetainedRows.plain (divider cs)=true.
Proof.
 rewrite bars. change (RetainedRows.plain (packFields (map rule cs))=true).
 induction cs as [|[[n l] r] t IH];[reflexivity|]. cbn [map packFields].
 apply SpanRow.combine;[|exact IH].
 assert (M:forall k,RetainedRows.plain (copies k 45)=true) by (induction k;[reflexivity|assumption]).
 change (RetainedRows.plain ([dash l]++copies (S n) 45++[dash r])=true).
 apply SpanRow.combine;[now destruct l|]. apply SpanRow.combine;[apply M|now destruct r].
Qed.
Lemma as_lines specs head data:
 physical (render specs head data)=lines specs head data.
Proof.
 rewrite wire.
 assert (A:forall xs,xs<>[] -> ClipboardWhitespace.physicalLines xs ->
    physical (PublicProgram.joined 10 xs)=xs) by exact ClipboardWhitespace.reparse.
 apply A;[discriminate|]. split;[apply row_plain|]. split;[apply divider_plain|].
 induction data;[exact I|]. split;[apply row_plain|exact IHdata].
Qed.

Definition line s:=physicalRow s Body [] [] s true true.
Definition wrap s:=EditRender.row s Body.
Lemma scan_row x:ContainerProgram.scan beginScope (124::x)=
 view Prose (pos (124::x) 0 0) beginScope.
 Proof.
 assert (D:descend (length (124::x)) (pos (124::x) 0 0)=([],pos (124::x) 0 0)) by reflexivity.
 unfold ContainerProgram.scan. cbn [stay beginScope active parents kept position complete openingIndent].
 unfold freshScope. cbn [pendingText]. rewrite D. unfold ContainerProgram.token. cbn [deep pendingText spare countSpaces].
 assert (F:FenceProgram.readFence (124::x)=None).
 { destruct x;[reflexivity|]. change (FenceProgram.nativeRow (124::FenceProgram.rowText (n::x))=None).
   now destruct (FenceProgram.rowText _) as [|u [|v t]]. }
 rewrite F. reflexivity. Qed.
Lemma canonical x:exists t,rowText x=124::t.
Proof. eexists;reflexivity. Qed.
Fixpoint pipe_rows xs:Prop:=match xs with
 | []=>True |x::t=>(exists tail,x=124::tail) /\ pipe_rows t end.
Lemma all_pipes specs head data:pipe_rows (lines specs head data).
Proof.
 split;[apply canonical|]. split;[eexists;reflexivity|].
 induction data;[exact I|]. split;[apply canonical|exact IHdata].
Qed.
Lemma scan_rows xs tail:pipe_rows xs ->
 RawSource.referenceRows beginScope (xs++tail)=map wrap xs++RawSource.referenceRows beginScope tail.
Proof.
 induction xs as [|x xs IH];[reflexivity|]. intros [[t ->] T].
 cbn [app RawSource.referenceRows]. rewrite scan_row. cbn [kind next]. now rewrite IH.
Qed.
Lemma physical_rows xs:pipe_rows xs ->
 physicalRows beginScope (map wrap xs)=map line xs.
Proof.
 induction xs as [|x xs IH];[reflexivity|]. intros [[t ->] T].
 cbn [map physicalRows wrap original role]. unfold tableContinuation. rewrite scan_row.
 cbn [next]. rewrite IH by exact T. f_equal.
 change (physicalRow (124::t) Body [] (firstn (length (124::t)-length (124::t)) (124::t))
      (124::t) true true=line (124::t)).
 assert (Z:forall n,n-n=0) by (intro n;exact (Restriction.cancel_end 0 n)). now rewrite Z.
Qed.

Fixpoint rectangular n (rs:list Line):Prop:=
 match rs with []=>True|r::t=>length r=n /\ rectangular n t end.
Record Grid:=grid {
 specs:list Spec;
 head:Line;
 data:list Line;
 nonzero:specs<>[];
 shape_ok:rectangular (length specs) (head::data)
}.
Definition encode g:=render (specs g) (head g) (data g).
Record Decoded:=decoded {
 align:list Alignment;
 matrix:list (list (list TablePayload.Value))
}.
Definition content g:=
 decoded (map alignment (specs g)) (map (map wanted) (head g::data g)).
Definition values refs fs:=map (TablePayload.read refs) fs.
Fixpoint remaining refs (ls:list SourceBlocks.Line) :=
 match ls with
 | []=>Some []
 | l::t=>match form l,remaining refs t with
    | TableRow false _ fs,Some rs=>Some (values refs fs::rs)
    | _,_=>None end end.
Definition decode refs (rs:list EditRender.Row) :=
 match blocks [] (physicalRows beginScope rs) with
 | h::d::tail=>match form h,form d,remaining refs tail with
   | TableRow true a xs,TableRule _,Some rows=>Some (decoded a (values refs xs::rows))
   | _,_,_=>None end
 | _=>None end.
Lemma codes_length xs:length (codes xs)=length xs.
Proof. apply RowIntervals.map_length. Qed.
Lemma read_cells refs xs:values refs (codes xs)=map wanted xs.
Proof.
 induction xs as [|c t IH];[reflexivity|]. unfold codes,values in *.
 cbn [map]. rewrite IH. unfold field. now rewrite TablePayload.round_trip.
Qed.
Lemma arity_positive (cs:list Spec) x:cs<>[] -> length x=length cs -> (x:Line)<>[].
Proof. destruct cs,x;congruence || discriminate || intuition discriminate. Qed.
Lemma as_header cs x:cs<>[] ->length x=length cs ->
 headerShape (line (rowText x)) (line (divider cs))=Some (map alignment cs,codes x).
Proof.
 intros N K. unfold headerShape. cbn [ordinary line permitsGrid roleAt continuesGrid andb SourceBlocks.payload].
 rewrite divider_shape.
 assert (K0:(match cs with []=>None | _=>Some (map alignment cs) end)=Some (map alignment cs))
   by (destruct cs;[contradiction|reflexivity]).
 rewrite K0. assert (A:length (map alignment cs)=length x) by now rewrite RowIntervals.map_length.
 assert (B:x<>[]) by (apply (arity_positive cs);assumption).
 destruct cs;[contradiction|]. cbn [map] in A|-*. rewrite A,read_row,codes_length,self_equal by assumption.
 reflexivity.
Qed.
Lemma as_data cs x:cs<>[] ->length x=length cs ->
 dataFields (map alignment cs) (line (rowText x))=Some (TableRow false (map alignment cs) (codes x)).
Proof.
 intros N K. assert (B:x<>[]) by (apply (arity_positive cs);assumption).
 unfold dataFields. cbn [ordinary line roleAt continuesGrid andb SourceBlocks.payload].
 rewrite RowIntervals.map_length,<-K,read_row,codes_length,self_equal by assumption.
 reflexivity.
Qed.
Lemma as_data_rows refs cs xs:cs<>[] ->rectangular (length cs) xs ->
 remaining refs (blocks (map alignment cs) (map line (rows xs)))=Some (map (map wanted) xs).
Proof.
 intro N. induction xs as [|x xs IH];intro H;[reflexivity|].
 destruct H as [K R]. unfold rows in *. cbn [map blocks].
 assert (A:isEmpty (map alignment cs)=false) by (destruct cs;[contradiction|reflexivity]).
 rewrite A,as_data by assumption. cbn [remaining form].
 rewrite IH,read_cells by exact R. reflexivity.
Qed.
Theorem standalone refs g:
 decode refs (map wrap (physical (encode g)))=Some (content g).
Proof.
 destruct g as [cs h t N [H T]]. unfold encode,content,decode. cbn [specs head data].
 rewrite as_lines,physical_rows by apply all_pipes.
 unfold lines. cbn [map blocks isEmpty]. rewrite as_header by assumption.
 cbn [form]. rewrite as_data_rows,read_cells by assumption. reflexivity.
Qed.
Print Assumptions standalone.
