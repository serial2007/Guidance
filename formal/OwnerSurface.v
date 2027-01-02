(* Specialization of the history admission to a concrete source reader.
   The theme supplies format keys and their decorations only. It cannot
   supply a second text, object, language, row order or grouping. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Native NativeEdit Rendering StringEditor
 Rank Balance Selection Restriction Damage ScopeBoundaries OwnerVersions
 HistoryPublication SessionHistory ObservedSession.
Require TableDocument TablePayload SourceBlocks StructuralProgram FragmentState SemanticProgram CapturedRows AuthoredFormat OwnerPath
 SourceMarkup OwnerSequence InlineOwners OwnerPublication AuthorityTrace
 ClipboardOrigin TransferClosure RootCoherence RecoveryPath AnchorStream
 CodeStream StyledPayload RowIntervals Lifetime DirectPaste ClipboardDelivery.

Record Theme:=theme {
 style:list SourceMarkup.Style->nat;
 face:nat->AuthoredFormat.Attributes
}.
Definition withCode mono a :=
 let open:=AuthoredFormat.attributes in
 match a with
 | AuthoredFormat.attributes _ _ l r y t title css _ _ size _ _ _ place
      b i s u _ fore back align over=>
   open false false l r y t title css [] false size [] [] [] place
      b i s u mono fore back align over end.
Fixpoint twice n:=match n with 0=>0|S k=>S (S (twice k)) end.
Fixpoint unpack n:=match n with
 | 0=>(false,0) | S 0=>(true,0)
 | S (S k)=>let '(m,i):=unpack k in (m,S i) end.
Definition tagged (mono:bool) k:=if mono then S (twice k) else twice k.
Lemma recover_style m k:unpack (tagged m k)=(m,k).
Proof.
 induction k as [|k IH];[now destruct m|].
 destruct m;cbn [tagged twice unpack] in *;now rewrite IH.
Qed.
Definition ink t g:=
 let '(mono,i):=unpack (FragmentState.face g) in withCode mono (face t i).
Definition character k mono c:=FragmentState.glyph c (tagged mono k) FragmentState.Plain.
Definition soft c:=if Nat.eqb c LF then PublicProgram.lineSep else c.
Definition value k x:=match x with
 | AnchorStream.Literal c=>[character k false c]
 | AnchorStream.EmbeddedValue (CodeStream.CodeValue s)=>map (fun c=>character k true (soft c)) s
 | AnchorStream.EmbeddedValue (CodeStream.ObjectValue obj)=>
   [FragmentState.glyph 65532 (tagged false k)
     (if RecoveryPath.formulaKind obj
      then FragmentState.Equation (RecoveryPath.payload obj) (RecoveryPath.display obj) 0
      else FragmentState.Picture (RecoveryPath.payload obj) (RecoveryPath.alt obj) (RecoveryPath.title obj) 0)]
 | AnchorStream.EmbeddedValue CodeStream.Unexpected=>[] end.
Definition unitsOf t (x:StyledPayload.Ink):=value (style t (fst x)) (snd x).
Definition structural code prior lang:=
 SemanticProgram.structure false code false prior false 0 0 false 0 0 lang [] None None.
Definition body:=structural false false [].
Definition Row:=(SemanticProgram.Structure*(list FragmentState.Glyph*FragmentState.Boundary))%type.
Definition atRoot role gs:Row:=(role,(gs,FragmentState.RootBreak)).
Definition line t label prior text:Row:=
 atRoot (structural true prior label) (map (character (style t []) true) text).
(* Changing the cell index cannot change the literals or embedded
   objects. The first row owns the frame marker. Any further paragraphs
   in the same cell are ordinary paragraph breaks. *)
Definition address r c code prior lang:=
 SemanticProgram.structure false code false prior false 0 0 false 0 0 lang [] (Some (r,c,1,1)) None.
Definition inCell t r c edge payload:list Row:=
 match payload with
 | TablePayload.Narrative xs=>[(address r c false false [],(flat_map (unitsOf t) xs,edge))]
 | TablePayload.Listing lang _ text=>
   let lines:=split text in
   let make:=fun prior boundary s=>(address r c true prior lang,
       (map (character (style t []) true) s,boundary)) in
   make false edge (headRow lines)::map (make true FragmentState.RootBreak) (tailRows lines)
 end.
Definition slot t height width r c parts:=
 let edge:=match r,c with
    | 0,0=>FragmentState.OpenGrid height width 0 0
    | _,_=>FragmentState.NextCell r c 1 1 0 end in
 match parts with
 | []=>inCell t r c edge (TablePayload.Narrative [])
 | x::xs=>inCell t r c edge x++flat_map (inCell t r c FragmentState.RootBreak) xs end.
Fixpoint across t height width r c cells: list Row:=match cells with
 | []=>[]
 | x::xs=>slot t height width r c x++across t height width r (S c) xs end.
Fixpoint down t height width r rows:list Row:=match rows with
 | []=>[]
 | x::xs=>across t height width r 0 x++down t height width (S r) xs end.
Definition exitRow:Row:=(body,([],FragmentState.CloseGrid)).
Definition table t g:=
 let matrix:=TableDocument.matrix g in
 down t (length matrix) (length (TableDocument.align g)) 0 matrix++[exitRow].
Definition heading n:=SemanticProgram.structure false false false false false n 0 false 0 0 [] [] None None.
Definition ruler:=SemanticProgram.structure false false true false false 0 0 false 0 0 [] [] None None.
Definition listRole style marker depth status prior :=
 SemanticProgram.structure false false false false prior 0 status false 0 depth [] [] None (Some (style,marker)).
Definition diagnostic :=
 SemanticProgram.structure true false false false false 0 0 false 0 0 [] [] None None.
Definition expand t item:list Row:=match item with
 | OwnerSequence.Item style marker depth status prior xs=>
   [atRoot (listRole style marker depth status prior) (flat_map (unitsOf t) xs)]
 | OwnerSequence.Diagnostic raw=>[atRoot diagnostic (map (character (style t []) true) raw)]
 | OwnerSequence.Heading n xs=>[atRoot (heading n) (flat_map (unitsOf t) xs)]
 | OwnerSequence.Divider=>[atRoot ruler []]
 | OwnerSequence.Paragraph xs=>[atRoot body (flat_map (unitsOf t) xs)]
 | OwnerSequence.Listing text lang=>
    let r:=split text in
    line t lang false (headRow r)::map (line t lang true) (tailRows r)
 | OwnerSequence.Table g=>table t g
 end.
(* Qt inserts a table at the end of the current paragraph. At the
   beginning of the document the initial root supplies that paragraph. *)
Definition opening items:list Row:=match items with
 | [] | OwnerSequence.Table _::_=>[atRoot body []]
 | _=>[] end.
(* A terminal rule supplies a final editing paragraph. It belongs
   to the document boundary and cannot travel with a middle splice. *)
Fixpoint closing items:list Row:=match items with
 | []=>[]
 | [OwnerSequence.Divider]=>[atRoot body []]
 | _::t=>closing t end.
Definition layout t items:=opening items++flat_map (expand t) items++closing items.
Definition expose t r g:=(FragmentState.character g,CapturedRows.payload g,
 CapturedRows.fixedRole (SemanticProgram.code r) (CapturedRows.actual g (ink t g))).
Definition packet t (x:Row):=(fst x,map (expose t (fst x)) (fst (snd x))).
Lemma closing_boundary t items:match map (packet t) (closing items) with
 | []=>True |h::_=>SemanticProgram.priorCode (fst h)=false end.
Proof.
 induction items as [|x xs IH];[exact I|].
 destruct x;try exact IH. destruct xs;[reflexivity|exact IH].
Qed.
Definition paragraph i (xs:list FragmentState.Glyph*FragmentState.Boundary):=
 FragmentState.paragraphOf i (FragmentState.headerStyle 0 (snd xs)) (fst xs).
Definition alignment a:=match a with
 | SourceBlocks.Default=>45 | SourceBlocks.Left=>76
 | SourceBlocks.Middle=>67 | SourceBlocks.Right=>82 end.
Definition frame item:=match item with
 | OwnerSequence.Table g=>[StructuralProgram.grid (length (TableDocument.matrix g)) (length (TableDocument.align g)) (map alignment (TableDocument.align g)) []]
 | _=>[] end.
Fixpoint number i (rs:list Row):FragmentState.Blocks:=
 match rs with []=>[]|(r,xs)::tail=>paragraph i xs::number (S i) tail end.
Fixpoint role n (rs:list Row):=match rs with
 | []=>body | (r,_)::tail=>match n with 0=>r|S k=>role k tail end end.
Definition dict t rs:=
 CapturedRows.dictionary (fun b=>role (FragmentState.paragraph b) rs) (ink t)
    (fun _=>None) (fun _ _=>(OwnerPath.contextual [] 0 0 0 0 0,[])).
Definition page t items:=AuthorityTrace.decoded (dict t (layout t items)) (number 0 (layout t items)) (flat_map frame items).
Definition reader refs (themeOf:bool->Theme) pure text:=
 let t:=themeOf pure in
 match OwnerSequence.decode refs text with
 | OwnerSequence.Done items=>page t items
 | _=>AuthorityTrace.decoded (dict t []) [] [] end.

Lemma at_index pre r gs rest:role (length pre) (pre++(r,gs)::rest)=r.
Proof. induction pre as [|[u v] pre IH];[reflexivity|exact IH]. Qed.
Lemma numbered t rs:forall pre,
 map (ClipboardOrigin.packetRow (dict t (pre++rs))) (number (length pre) rs)=map (packet t) rs.
Proof.
 induction rs as [|[r gs] tail IH];intro pre;[reflexivity|].
 cbn [map number]. f_equal.
 - unfold ClipboardOrigin.packetRow,ClipboardOrigin.expose,dict,paragraph.
   cbn [CapturedRows.roleOf CapturedRows.inkOf FragmentState.paragraph FragmentState.letters].
   now rewrite at_index.
 - specialize (IH (pre++[(r,gs)])). rewrite length_app,comm,<-app_assoc in IH. exact IH.
Qed.
Theorem code_columns t k c mono :
 expose t body (character k mono c)=(c,None,Some mono).
Proof.
 unfold expose,character,ink. cbn [FragmentState.face].
 rewrite recover_style. destruct (face t k). reflexivity.
Qed.
Theorem listing_rows t s lang :
 map (packet t) (expand t (OwnerSequence.Listing s lang))=
 let chars:=map (fun c=>(c,@None (bool*Text*Text*Text*bool),Some true)) in
 let rows:=split s in
 (structural true false lang,chars (headRow rows))::
 map (fun x=>(structural true true lang,chars x)) (tailRows rows).
Proof.
 assert (M:forall prior x,packet t (line t lang prior x)=
    (structural true prior lang,map (fun c=>(c,None,Some true)) x)).
 { intros prior x. unfold packet,line,atRoot. cbn [fst snd]. f_equal.
   induction x as [|c x IH];[reflexivity|]. cbn [map]. rewrite IH.
   unfold expose,character,ink. cbn [FragmentState.face].
   rewrite recover_style. destruct (face t (style t [])). reflexivity. }
 cbn [expand map]. rewrite M. f_equal.
 induction (tailRows (split s));[reflexivity|]. cbn [map]. now rewrite M,IHl.
Qed.
Print Assumptions code_columns.
Print Assumptions listing_rows.
