(* A native command supplies inputs, never a replacement tape, frame
   vector, output program or proposed owner. A range is interpreted on
   the preceding revision only. The direct paste has its own typed action. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Native NativeEdit Operations Rendering StringEditor
 Rank Balance Selection Restriction Damage ScopeBoundaries.
Require TerminalProjection IMEIntent Lifetime SourceCall IntentTape SemanticProgram NativeEntries UnifiedEdit.
Inductive Operation :=
 | DeleteRange (invocation:UnifiedEdit.Args NativeEntries.F_WritingPage_eraseText)
 | TypeRun (anchor focus:nat) (input:string) (style:option Text)
 | Number (header ordinal:nat)
 | Unlist (header:nat)
 | SetInk (anchor focus:nat) (style:option Text)
 | InputEvent (limit:nat) (request:IMEIntent.Event).
(* Captured from the publisher that ran, not inferred by comparing two
   versions. A non-terminal publisher still uses its ordinary owner proof. *)
Record Bound := bound {
 revision:Lifetime.Ticket; operation:Operation;
 terminalReceipt:option TerminalProjection.Publication
}.

Definition deletion (invocation:UnifiedEdit.Args NativeEntries.F_WritingPage_eraseText) :=
 let '(_, (c,_)):=invocation in
 match UnifiedEdit.cursorAnchor c,UnifiedEdit.cursorPoint c with
 | Offset a,Offset z=>
   if UnifiedEdit.cursorComplex c then None else Some [IntentTape.Erase a z]
 | _,_=>None end.
Definition role u:=match u with IntentTape.Start r |IntentTape.Glyph r _ _=>r end.
Definition typed old a z input style :=
 match skipn (Kernel.lowerEdge a z) (IntentTape.tape old) with
 | []=>None
 | h::_=>IntentTape.replace old a z
       (map (fun c=>IntentTape.Glyph (IntentTape.stable (role h)) c style) (units input)) end.
Definition recolor style u:=match u with
 | IntentTape.Start r=>IntentTape.Start r
 | IntentTape.Glyph r c _=>IntentTape.Glyph r c style end.
Definition ink old a z style :=
 let i:=S (Kernel.lowerEdge a z) in
 let n:=Kernel.upperEdge a z-Kernel.lowerEdge a z in
 let prior:=IntentTape.tape old in
 let fresh:=map (recolor style) (firstn n (skipn i prior)) in
 option_map (fun t=>IntentTape.sheet t (IntentTape.frames old)) (IntentTape.applyRange prior i n fresh).
Definition listed r label :=
 let open:=SemanticProgram.structure in
 match r with
 | SemanticProgram.structure literal code rule c _ heading _ hard q indent language css cell _ attrs=>
    open literal code rule c false heading 0 hard q indent language css cell label attrs end.
Fixpoint untilBreak xs :=
 match xs with IntentTape.Glyph _ _ _::tail=>S (untilBreak tail) | _=>0 end.
Definition changeList old i label :=
 match skipn i (IntentTape.tape old) with
 | IntentTape.Start r::tail=>
    IntentTape.applyOp old (IntentTape.Reclassify i (S (untilBreak tail)) (listed r label))
 | _=>None end.
Definition issue before request :=
 match request with
 | InputEvent limit x=>IMEIntent.intended limit before x
 | TypeRun a z text style=>typed before a z text style
 | SetInk a z style=>ink before a z style
 | Number i n=>match SemanticProgram.marker [] [] n with
     | Some prefix=>changeList before i (Some (1,prefix)) |None=>None end
 | Unlist i=>changeList before i None
 | DeleteRange args=>match deletion args with
   | Some plan=>IntentTape.run before plan |None=>None end
 end.
Definition execute ticket old input :=
 if SourceCall.equalTicket (revision input) ticket then
   match operation input with
   | InputEvent limit x=>IMEIntent.execute limit old x
   | request=>issue old request end
 else None.
Lemma bound_effect ticket old input out:
 execute ticket old input=Some out ->
 revision input=ticket /\ issue old (operation input)=Some out.
Proof.
 unfold execute. destruct (SourceCall.equalTicket _ _);[|discriminate].
 destruct (operation input);cbn [issue];try tauto.
 rewrite IMEIntent.issued;tauto.
Qed.

Lemma unchanged_frames old request out :
 issue old request=Some out ->IntentTape.frames out=IntentTape.frames old.
Proof.
 assert (P:forall a z body,IntentTape.replace old a z body=Some out ->
    IntentTape.frames out=IntentTape.frames old).
 { unfold IntentTape.replace. intros a z body. destruct (IntentTape.applyRange _ _ _ _);
      [now injection 1 as <-|discriminate]. }
 assert (M:forall i label,changeList old i label=Some out ->
    IntentTape.frames out=IntentTape.frames old).
 { unfold changeList. intros i label. destruct (skipn i _) as [|[r|] t];try discriminate.
   cbn [IntentTape.applyOp]. destruct (IntentTape.applyRange _ _ _ _);[now injection 1 as <-|discriminate]. }
 destruct request as [[w [c [d []]]]|a z text f|i n|i|a z f|limit x].
 - cbn [issue deletion]. destruct (UnifiedEdit.cursorAnchor c),(UnifiedEdit.cursorPoint c);try discriminate.
   destruct (UnifiedEdit.cursorComplex c);[discriminate|].
   cbn [IntentTape.run IntentTape.applyOp]. destruct (IntentTape.replace _ _ _ _) eqn:R;
    [injection 1 as <-;now apply (P _ _ _ R)|discriminate].
 - unfold issue,typed. destruct (skipn (Kernel.lowerEdge a z) (IntentTape.tape old));[discriminate|apply P].
 - cbn [issue]. destruct (SemanticProgram.marker _ _ _);[apply M|discriminate].
 - apply M.
 - unfold issue,ink. destruct (IntentTape.applyRange _ _ _ _);[now injection 1 as <-|discriminate].
 - apply IMEIntent.kept.
Qed.
Print Assumptions unchanged_frames.
