(* Locate a single field in a mixed document by structural rank.
   No glyph search, cached paragraph offset or requested cell length is
   needed. A code continuation is identified on the actual projection. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Selection Restriction Damage ScopeBoundaries OwnerSurface.
Require TableDocument TablePayload OwnerSequence OwnerRows RowIntervals SemanticProgram
 FragmentState PublicProgram ClipboardWhitespace OwnerPublication.

Definition contents (rs:list OwnerRows.Presented):=match rs with
 | []=>[]
 | h::t=>h::OwnerRows.continuation t end.
Definition indices r c (xs:list OwnerRows.Presented):=
 map (fun x=>SemanticProgram.cell (fst x)) xs=
 map (fun _=>Some (r,c,1,1)) xs.
Lemma columns t h w r start left value right:
 across t h w r start (left++value::right)=
 across t h w r start left++
 slot t h w r (length left+start) value++
 across t h w r (S (length left+start)) right.
Proof.
 revert start. induction left;intro start;[reflexivity|].
 cbn [app across length Nat.add]. rewrite IHleft,<-plus_n_Sm,<-!app_assoc. reflexivity.
Qed.
Lemma rows t h w start above value below:
 down t h w start (above++value::below)=
 down t h w start above++
 across t h w (length above+start) 0 value++
 down t h w (S (length above+start)) below.
Proof.
 revert start. induction above;intro start;[reflexivity|].
 cbn [app down length Nat.add]. rewrite IHabove,<-plus_n_Sm,<-!app_assoc. reflexivity.
Qed.
Lemma after_cell t h w r c right below rest:
 OwnerRows.boundary (map (packet t)
    (across t h w r (S c) right++down t h w (S r) below++exitRow::rest)).
Proof.
 destruct right as [|[|[x|l css text] xs] right];try reflexivity.
 cbn [across app]. generalize (S r). induction below as [|[|[|[x|l css text] xs] tail] below IH];
   intro n;try reflexivity. apply IH.
Qed.
Definition codeLine r c l prior x:OwnerRows.Presented:=
 (address r c true prior l,OwnerRows.chars x).
Lemma listing t h w r c l css x:
 map (packet t) (slot t h w r c [TablePayload.Listing l css x])=
 let lines:=split x in
 codeLine r c l false (headRow lines)::map (codeLine r c l true) (tailRows lines).
Proof.
 assert (E:forall prior y edge,
   packet t (address r c true prior l,(map (character (style t []) true) y,edge))=
   codeLine r c l prior y).
 { intros prior y edge. unfold packet,codeLine,OwnerRows.chars. cbn [fst snd]. f_equal.
   induction y as [|a y IH];[reflexivity|]. cbn [map]. rewrite IH.
   unfold expose,character,ink. cbn [FragmentState.face]. rewrite recover_style.
   destruct (face t (style t [])). reflexivity. }
 unfold slot. cbn [inCell flat_map]. rewrite append_nil. cbn [map]. rewrite E. f_equal.
 induction (tailRows (split x)) as [|a xs IH];[reflexivity|]. cbn [map]. now rewrite E,IH.
Qed.
Lemma more r c lang xs rest:OwnerRows.boundary rest ->
 OwnerRows.continuation (map (codeLine r c lang true) xs++rest)=map (codeLine r c lang true) xs.
Proof.
 intro B. induction xs;[destruct rest;[reflexivity|cbn [map app OwnerRows.continuation];now rewrite B]|].
 cbn [map app OwnerRows.continuation codeLine fst address SemanticProgram.priorCode]. now rewrite IHxs.
Qed.
Lemma one t h w r c x rest:OwnerRows.boundary rest ->
 let emitted:=map (packet t) (slot t h w r c [x]) in
 contents (emitted++rest)=emitted /\ indices r c emitted.
Proof.
 intro B. destruct x as [xs|lang css text].
 - split;reflexivity || (destruct rest;[reflexivity|cbn [contents slot inCell flat_map map app OwnerRows.continuation];now rewrite B]).
 - cbv zeta. rewrite listing. split.
   + cbn [contents app]. now rewrite more.
   + unfold indices. cbn [map]. f_equal.
     induction (tailRows (split text));[reflexivity|]. cbn [map]. f_equal. exact IHl.
Qed.
Definition first t prefix g above left:=
 let n:=length above in
 let h:=length (TableDocument.matrix g) in let w:=length (TableDocument.align g) in
 length (map (packet t) (opening (prefix++[OwnerSequence.Table g])++
   flat_map (expand t) prefix++down t h w 0 above++across t h w n 0 left)).
Definition selected t prefix g above left actual:=
 contents (skipn (first t prefix g above left) actual).
Theorem addressed t prefix g suffix above left x right below actual:
 actual=map (packet t) (layout t (prefix++OwnerSequence.Table g::suffix)) ->
 TableDocument.matrix g=above++(left++[x]::right)::below ->
 let field:=selected t prefix g above left actual in
 field=map (packet t) (slot t (length (TableDocument.matrix g)) (length (TableDocument.align g))
          (length above) (length left) [x]) /\
 indices (length above) (length left) field.
Proof.
 intros E M field. unfold field,selected,first. rewrite E.
 unfold layout. rewrite flat_join.
 assert (O:opening (prefix++OwnerSequence.Table g::suffix)=opening (prefix++[OwnerSequence.Table g]))
   by (destruct prefix;reflexivity).
 rewrite O. cbn [flat_map expand]. unfold table.
 generalize (length (TableDocument.matrix g)) (length (TableDocument.align g)). intros h w.
 rewrite M,rows,<-plus_n_O,columns,<-plus_n_O.
 set (a:=opening _). set (b:=flat_map _ prefix). set (p:=down _ _ _ _ above).
 set (q:=across _ _ _ _ _ left). set (target:=slot _ _ _ _ _ [x]).
 set (r:=across _ _ _ _ _ right). set (z:=down _ _ _ _ below).
 set (u:=flat_map (expand t) suffix++closing (prefix++OwnerSequence.Table g::suffix)).
 rewrite <-!app_assoc. fold u.
 rewrite !(app_assoc a b),!(app_assoc (a++b) p),(app_assoc ((a++b)++p) q).
 rewrite (RowIntervals.map_join (packet t) (((a++b)++p)++q)),OwnerRows.skip,(RowIntervals.map_join (packet t) target).
 pose proof (one t h w (length above) (length left) x _
    (after_cell t h w (length above) (length left) right below u)) as H.
 cbv zeta in H. destruct H as [H I]. fold target r z in H. cbn [app] in *.
 rewrite H. auto.
Qed.

Require PublicSelection.
(* A physical blank is a code row even when it contributes no glyphs.
   Rectangular copy removes precisely the final structural break. *)
Definition fieldRows xs:=PublicSelection.fieldRows (map PublicProgram.CellCode xs) false.
Lemma field_units x xs:
 flat_map PublicProgram.exposed (fieldRows (x::xs))=
   PublicProgram.joined LF (x::xs)++[LF].
Proof.
 revert x. induction xs as [|y t IH];intro x.
 - unfold fieldRows. cbn [map PublicSelection.fieldRows PublicProgram.joined].
   rewrite append_nil,ClipboardWhitespace.one_row,append_nil. reflexivity.
 - change (flat_map PublicProgram.exposed
    (PublicSelection.asRow (PublicProgram.CellCode x) true false++fieldRows (y::t))=
       (x++LF::PublicProgram.joined LF (y::t))++[LF]).
   rewrite flat_join,ClipboardWhitespace.one_row,IH,<-!app_assoc. reflexivity.
Qed.
Lemma one_break s:PublicProgram.chop (s++[LF])=s.
Proof.
 induction s;[reflexivity|]. cbn [app PublicProgram.chop].
 destruct s;[reflexivity|]. now rewrite IHs.
Qed.
Definition copied rs:=PublicProgram.plainText true (fieldRows (map OwnerRows.text rs)).
Theorem listing_copy t h w r c label css s:
 let rs:=map (packet t) (slot t h w r c [TablePayload.Listing label css s]) in
 OwnerRows.exported rs=Some (label,physical s) /\ copied rs=map PublicProgram.newline s.
Proof.
 cbv zeta. rewrite listing.
 assert (D:forall prior x,OwnerRows.text (codeLine r c label prior x)=x).
 { intros prior x. exact (OwnerRows.read_text label prior x). }
 assert (L:map OwnerRows.text (codeLine r c label false (headRow (split s))::
       map (codeLine r c label true) (tailRows (split s)))=physical s).
 { unfold physical. cbn [map]. rewrite D. f_equal.
   induction (tailRows (split s));[reflexivity|]. cbn [map]. now rewrite D,IHl. }
 split.
 - unfold OwnerRows.exported. rewrite L. reflexivity.
 - unfold copied,PublicProgram.plainText. rewrite L. unfold physical.
   rewrite field_units,one_break.
   pose proof (OwnerPublication.payload s) as P. unfold ClipboardWhitespace.shared,physical in P. now rewrite P.
Qed.
Definition delivered t items actual:=
 forall prefix g suffix above left x right below,
 items=prefix++OwnerSequence.Table g::suffix ->
 TableDocument.matrix g=above++(left++[x]::right)::below ->
 let field:=selected t prefix g above left actual in
 let r:=length above in let c:=length left in
 indices r c field /\
 match x with
 | TablePayload.Listing lang css s=>
    OwnerRows.exported field=Some (lang,physical s) /\ copied field=map PublicProgram.newline s
 | TablePayload.Narrative xs=>
    field=[(address r c false false [],
       map (expose t (address r c false false [])) (flat_map (unitsOf t) xs))]
 end.
Theorem same_cells t items actual:
 actual=map (packet t) (layout t items) ->delivered t items actual.
Proof.
 intros A prefix g suffix above left x right below E T f r c.
 rewrite E in A.
 destruct (addressed t prefix g suffix above left x right below actual A T) as [F I].
 fold f in F,I. split;[exact I|]. rewrite F.
 destruct x;[reflexivity|apply listing_copy].
Qed.
Print Assumptions same_cells.
