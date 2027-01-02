(* One selected tree. The text, rich projection and file bundle are
   computed, never supplied alongside this tree. Selection-local piece
   positions are rebased after clipping the incoming run. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Selection Restriction Damage ScopeBoundaries PublicProgram PublicClipboard.
Require InlineScope PublicKernel FenceLexer FenceWriter.

Record Run:=run {
  value:Text; pos:nat; image:bool; math:bool; mono:bool; displayMode:bool;
  source:Text; url:Text; label:Text; caption:Text;
  bold:bool; italic:bool; strike:bool
}.
Definition crop a z x :=clipped (value x) (pos x) a z.
Definition issued a z x :=
 let t:=crop a z x in
 part (image x) (math x) (mono x) (displayMode x)
    (if andb (image x) (math x) then source x else t)
    (url x) (label x) (caption x) (length t)
    (bold x) (italic x) (strike x) 0 (length t).
Definition rawOf (p:Part):=
 if picture p then FenceLexer.copies (instances p) 65532 else data p.
Definition asPiece (p:Part) :=
 piece (rawOf p) (if andb (picture p) (tex p) then data p else [])
       (description p) (andb (picture p) (tex p)) (picture p) (display p) 0.
Definition rebase p :=
 let x:=asPiece p in slice false [] [x] 0 (length (raw x)) false false.

Lemma entire x:clipped x 0 0 (length x)=x.
Proof. pose proof (clip_exact [] x [] 0) as E. cbn [app length Nat.add] in E.
 now rewrite append_nil in E.
Qed.

(* Only the path of a non-formula image may be relocated. The naming
   service never receives or replaces the content of any other part. *)
Definition relocate (name:Text->Text) p :=
 if andb (picture p) (negb (tex p)) then
   part true false (fixed p) (display p) (data p) (name (path p))
        (description p) (PublicProgram.caption p) (instances p) (heavy p) (slant p)
        (PublicProgram.strike p) (trimFirst p) (trimSize p)
 else p.

Definition renamedGroup name g :=
 group (linked g) (dest g) (title g) (map (relocate name) (members g)).
Definition renamedRow name b:=match b with
 | Body n prefix rule gs=>Body n prefix rule (map (renamedGroup name) gs)
 | _=>b end.
Definition renamedCell name c :=
 field (lead c) (map (renamedRow name) (paragraphs c)) (PublicProgram.before c) (PublicProgram.after c) (columnSpan c).
Definition renamed name b:=match b with
 | Prose depth paragraph=>Prose depth (renamedRow name paragraph)
 | Table portable widths fields=>Table portable widths (map (map (renamedCell name)) fields)
 | _=>b end.

Definition rowParts b:=match b with
 | Literal v=>[slice true v [] 0 (length v) false false]
 | CellCode v=>[slice false [] [piece v [] [] false false false 0] 0 (length v) false false]
 | Body _ _ _ gs=>map rebase (flat_map members gs)
 end.
Definition asRow (b:FieldBlock) (selected tab_:bool):=
 let end_:=slice (match b with Literal _=>true|_=>false end) [] [] 0 0 selected tab_ in
 rowParts b++[end_].
Fixpoint fieldRows (rows:list FieldBlock) lastTab :=
 match rows with
 | []=>[]
 | h::t=>asRow h true (match t with []=>lastTab|_=>false end)++fieldRows t lastTab end.
Fixpoint cells (rect:bool) (row:list Field) :=
 match row with
 | []=>[]
 | h::t=>(if lead h then fieldRows (paragraphs h) (andb rect (Nat.ltb (columnSpan h) (S (length t))))
          else [])++cells rect t end.
Fixpoint listing (rows:list Text) ends :=
 match rows with
 | []=>[]
 | x::t=>asRow (CellCode x) (match t with []=>ends|_=>true end) false++listing t ends end.
Definition lines rect (b:Block) ends :=
 match b with
 | Prose _ f=>asRow f ends false
 | Listing _ xs=>listing xs ends
 | Table _ _ matrix=>flat_map (cells rect) matrix end.
Fixpoint exposedRows rect (bs:list Block):list Slice:=
 match bs with []=>[] | b::t=>lines rect b (match t with []=>false|_=>true end)++exposedRows rect t end.
Definition visiblePiece s :=
 (if literalRow s then [piece (literalUnits s) [] [] false false false 0] else pieces s)++
 if sep s then [piece (boundary true (tab s)) [] [] false false false 0] else [].
