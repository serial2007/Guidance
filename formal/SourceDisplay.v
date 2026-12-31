(* The public entry takes a string, commands and file cuts. No lexer,
   observation tape, cache, hit list, or damage range is a parameter. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Rendering StringEditor DirectUpdate RawSource
  ContainerProgram ContainerRepairProgram ScopeNative Scopes ScopeBoundaries
  SourceLex SourceMarkup SourceBlocks SourceLayers SourceWindow SourceEffects.
Set Implicit Arguments.

(* A lookup key owns its container, all neighbouring lines forming the
   peer group, and the effective definition environment. An edit to a
   definition can invalidate an earlier line with unchanged spelling. *)
Inductive Work :=
 | Section (base:nat) (ls:list SourceBlocks.Line)
 | Island (l:SourceBlocks.Line).
Record Job := job { bindings:Attributes; action:Work }.
Definition perform (_:bool) j :=
 match action j with
 | Section base ls=>parseGroup (bindings j) base ls
 | Island l=>independent (bindings j) l
 end.
Definition jobEq (a b:Job) : {a=b}+{a<>b}.
Proof. repeat decide equality. Defined.

(* Count slots without running the inline lexer. Grid code has one
   owner. A paragraph separator inside a code cell has zero cuts. *)
Fixpoint slots fields :=
 match fields with
 | []=>0
 | cell::tail=>length (cellRows cell)+slots tail
 end.
Definition heightOf l :=
 match form l with TableRow _ _ fs=>slots fs | _=>1 end.
Lemma cell_count refs head c align i ls :
 length (cellParts refs head c align i ls)=length ls.
Proof. revert i. induction ls;intro;[reflexivity|]. cbn [cellParts length];now rewrite IHls. Qed.
Lemma table_count refs head fields : forall c align,
 length (tableParts refs head c align fields)=slots fields.
Proof.
 induction fields as [|x xs IH];intros c [|a rest];try reflexivity;
 cbn [tableParts slots];rewrite length_app,cell_count,IH;reflexivity.
Qed.
Lemma island_count refs l : length (independent refs l)=heightOf l.
Proof. unfold independent,heightOf. destruct (form l);try reflexivity;apply table_count. Qed.
Lemma group_count refs base ls : length (parseGroup refs base ls)=length ls.
Proof.
 unfold parseGroup. generalize (inspect refs (joinRows ls)). generalize 0.
 induction ls;intros;[reflexivity|]. cbn [projectGroup length]. now rewrite IHls.
Qed.

Fixpoint work fuel refs base ls :=
 match ls,fuel with
 | [],_=>[]
 | _,0=>map (fun l=>job refs (Island l)) ls
 | l::tail,S n=>
   if paragraph l then
     let '(near,rest):=prosePrefix tail in
     job refs (Section base (l::near))::work n refs (base+S (length near)) rest
   else job refs (Island l)::work n refs (base+heightOf l) tail
 end.
Definition jobs rs :=
 let ls:=structure rs in work (length ls) (dictionary ls) 0 ls.
Lemma islands refs ls :
 flat_map (perform true) (map (fun l=>job refs (Island l)) ls)=flat_map (independent refs) ls.
Proof. induction ls;cbn [map flat_map perform action bindings];congruence. Qed.
Lemma ordered fuel refs : forall base ls,
 flat_map (perform true) (work fuel refs base ls)=prepare fuel refs base ls.
Proof.
 induction fuel as [|n IH];intros base [|l tail];try reflexivity.
 - apply islands.
 - cbn [work prepare]. destruct (paragraph l).
   + destruct (prosePrefix tail) as [near rest].
     cbn [flat_map perform action bindings]. rewrite IH,group_count. reflexivity.
   + cbn [flat_map perform action bindings]. now rewrite IH,island_count.
Qed.
Definition Scans := list (Job*list Part).
Definition collect (cache:Scans) := flat_map (@snd Job (list Part)) cache.
Lemma unpack tasks :
 collect (EditRender.fresh perform true tasks)=flat_map (perform true) tasks.
Proof. unfold collect,EditRender.fresh. induction tasks;cbn [map flat_map snd];congruence. Qed.
Theorem scanner_refinement rs old :
 collect (update perform jobEq true (jobs rs) (EditRender.fresh perform true old))=documentParts rs.
Proof. rewrite local_equals_fresh,unpack. apply ordered. Qed.

(* A paint instruction retains the source-level object descriptor. Text
   and object glyphs at the same position are not interchangeable. *)
Definition rubySide (f:Style) :=
 match f with
 | HtmlFace name _ _ _=>orb (SourceLex.same name "rt"%md)
                             (SourceLex.same name "rp"%md)
 | _=>false end.
Definition content (r:Run) : Text :=
 if SourceLex.any rubySide (marks r) then [] else match object r with
 | TextRun t | CodeRun t=>t
 | LinkText label _ _=>label
 | Picture _ _ _ | Equation _ _=>[65532]
 | SoftBreak=>[32] | HardBreak=>[LF]
 | _=>[]
 end.
Record Decorations := decorated {
 location:Site; runs:list Run; sheet:Text; language:Text;
 tableRules:list (Text*Attributes); runStyles:list (nat*Attributes); repairMode:bool
}.
Definition sheetAt (r:Run) :=
 match object r with SheetText _ css=>Some css | _=>None end.
Fixpoint activeSheet rs prior :=
 match rs with
 | []=>prior
 | h::tail=>activeSheet tail (match sheetAt h with None=>prior | Some css=>css end)
 end.
Definition mode l (css lang:Text) :=
 match l with
 | Field _ _ _ _ | Separator _=> (css,[])
 | Outer (TableFault _) _ _ | Outer Gap _ _ | Outer Hidden _ _=> (css,[])
 | Outer (Fenced Code) _ _=>([],lang)
 | _=>([],[])
 end.
Definition resolvedStyle bad heading fenced lang r : nat*Attributes :=
 if bad:bool then (0,[]) else resolveFace heading fenced lang r.
Definition applied bad site ink css lang :=
 let heading:=match site with Outer (Heading _) _ _=>true|_=>false end in
 let fenced:=match site with Outer (Fenced Code) _ _=>true|_=>false end in
 decorated site ink css lang (sheetRules (length css) css)
    (map (resolvedStyle bad heading fenced lang) ink) bad.
Record PaintKey := item { geometry:RowKey; appearance:Decorations }.
Definition emitPaint c k := (paintRow c (geometry k),appearance k).
Definition sameItem (a b:PaintKey) : {a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Fixpoint paintKeys c (rows:list (Site*list Run*Row)) y number css lang :=
 match rows with
 | []=>[]
 | (site,ink,r)::tail=>
   let '(prevSheet,prevLang):=mode site css lang in
   let resolvedSheet:=activeSheet ink prevSheet in
   let language:=match role r with Opening=>original r | _=>prevLang end in
   let visible:=if sourceMode c then original r else flat_map content ink in
   let line:=row visible (role r) in
   let next:=if sourceMode c then S number else if isCode line then S number else 1 in
   item (key line y number) (applied (isError r) site ink resolvedSheet language)::
     paintKeys c tail (y+height c line) next resolvedSheet language
 end.
(* Switching to source presents physical rows, including every pipe,
   delimiter and invisible definition. A cell paragraph is never a
   physical source row. No inherited body attribute enters this pass. *)
Definition sourceRequests c syntax :=
 map (fun k=>item k (applied false (Outer Paragraph [] []) [] [] []))
     (Rendering.layout c (map (fun r=>row (original r) Body) syntax) 0 1).
Definition requests c syntax parts plan :=
 if sourceMode c then sourceRequests c syntax
 else paintKeys c (resolved parts (masks plan)) 0 1 [] [].
Definition Image := list (PaintKey*(option Draw*Decorations)).
Record Frame := frame {
 structural:list Row; sections:list Part; decisions:list (Unit*bool); rendered:Image
}.

(* Cold opening reads the file from scratch. Its fence check visits
   actual later rows, and it resolves E by grouping connected intervals. *)
Definition reopen c (s:string) :=
 let syntax:=fromString s in
 let parts:=documentParts syntax in
 let result:=paintFirst false [] (Scopes.blocks 0 0 (map partUnit parts)) in
 frame syntax parts result (EditRender.fresh emitPaint c (requests c syntax parts result)).

Lemma source_rows c syntax : forall y n,
 map (fun k=>original (line k))
    (Rendering.layout c (map (fun r=>row (original r) Body) syntax) y n)=map original syntax.
Proof.
 induction syntax as [|h t IH];intros;[reflexivity|].
 cbn [map Rendering.layout original line]. now rewrite IH.
Qed.
Lemma erase_paint c keys :
 map (fun p=>original (line (geometry (fst p))))
    (EditRender.fresh emitPaint c (map (fun k=>item k (applied false (Outer Paragraph [] []) [] [] [])) keys))=
 map (fun k=>original (line k)) keys.
Proof.
 induction keys;[reflexivity|].
 unfold EditRender.fresh in *. cbn [map fst geometry]. now rewrite IHkeys.
Qed.
Theorem source_view_all_rows c s :
 sourceMode c=true ->
 map (fun p=>original (line (geometry (fst p)))) (rendered (reopen c s)) =
 physical (units s).
Proof.
 intro raw. unfold reopen. cbn [rendered]. unfold requests. rewrite raw.
 unfold sourceRequests. rewrite erase_paint,source_rows. unfold fromString.
 rewrite <-(raw_roles ContainerProgram.horizontal). apply fence_cover.
Qed.

Print Assumptions source_view_all_rows.
