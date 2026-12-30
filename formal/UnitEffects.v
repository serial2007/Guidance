(* Low-level correspondence between paint runs and linear selections. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Balance StringEditor DirectUpdate Rendering RawSource
  ScopeNative Scopes ScopeBoundaries SourceLex SourceMarkup SourceBlocks
  SourceLayers SourceEffects SourceWindow SourceDisplay SourceReport
  SourcePriority EffectProgram.
Open Scope md_scope.

(* Resolve intervals independently of fragment splitting by the native
   fonts. A run of length n contributes n observations. Objects contribute
   one unit and hard breaks consume their own coordinate. *)
Record Ink := atUnit {
 spelling:nat; owner:Site; payload:Operation; ancestors_:list Style;
 inRepair:bool; traits:nat; computed:Attributes; sheet_:list (Text*Attributes); info:Text
}.
Definition glyphs bad site rules info r f :=
 map (fun c=>atUnit c site (object r) (marks r) bad (fst f) (snd f) rules info) (content r).
Fixpoint zipInk bad site rules info rs fs :=
 match rs, fs with
 | r::tail,f::rest=>glyphs bad site rules info r f++zipInk bad site rules info tail rest
 | _,_=>[] end.
Definition unpacked (d:Decorations) :=
 zipInk (repairMode d) (location d) (tableRules d) (language d) (runs d) (runStyles d).
Definition tape (frame_:Frame) :=
 flat_map (fun p=>unpacked (snd (snd p))) (rendered frame_).
Definition headingAt site :=
 match site with Outer (Heading _) _ _=>true|_=>false end.
Definition fenceAt site :=
 match site with Outer (Fenced Code) _ _=>true|_=>false end.
Definition measure bad site css info rs :=
 flat_map (fun r=>glyphs bad site (sheetRules (length css) css) info r
       (resolvedStyle bad (headingAt site) (fenceAt site) info r)) rs.
Lemma no_truncation bad site css info rs :
 unpacked (applied bad site rs css info)=measure bad site css info rs.
Proof.
 unfold applied,unpacked,measure,headingAt,fenceAt. cbn [location tableRules language runs runStyles repairMode].
 induction rs as [|r tail IH];[reflexivity|].
 cbn [flat_map map zipInk]. now rewrite IH.
Qed.
Lemma exact_glyphs bad site css info rs :
 map spelling (measure bad site css info rs)=flat_map content rs.
Proof.
 unfold measure. induction rs as [|r rest IH];[reflexivity|].
 cbn [flat_map]. unfold glyphs in *. generalize (content r).
 intro cs. induction cs;[exact IH|]. cbn [map app spelling]. now rewrite IHcs.
Qed.

(* Reference traversal emits characters immediately. It has no paint
   cache, no clipping, and does not consume the output of paintKeys. *)
Fixpoint readInk (es:list Entry) css info :=
 match es with
 | []=>[]
 | (site,rs,r)::tail=>
    let sheet:=activeSheet rs
      (match site with Field _ _ _ _|Separator _|Outer (TableFault _) _ _|Outer Gap _ _|Outer Hidden _ _=>css|_=>[] end) in
    let lang:=match role r with Opening=>original r
              | _=>if fenceAt site then info else [] end in
    measure (isError r) site sheet lang rs ++ readInk tail sheet lang
 end.
Definition coldInk c (s:string) :=
 let ps:=documentParts (fromString s) in
 if sourceMode c then [] else
 readInk (resolved ps (masks (paintFirst false [] (Scopes.blocks 0 0 (map partUnit ps))))) [] [].
Lemma all_paint c es : forall y n css lang,
 flat_map (fun p=>unpacked (snd (snd p)))
   (EditRender.fresh emitPaint c (paintKeys c es y n css lang))=readInk es css lang.
Proof.
 induction es as [|[[site rs] r] rest IH];intros;[reflexivity|].
 cbn [paintKeys readInk]. unfold EditRender.fresh in *.
 destruct site as [form_ a path| | ];try destruct form_;
 cbn [mode fenceAt map flat_map emitPaint appearance snd];
 try (rewrite no_truncation,IH;reflexivity).
 destruct role_;cbn [mode fenceAt map flat_map emitPaint appearance snd];
 rewrite no_truncation,IH;reflexivity.
Qed.
Lemma readback c s : tape (reopen c s)=coldInk c s.
Proof.
 unfold tape,reopen,coldInk. cbn [rendered]. unfold requests. destruct (sourceMode c).
 - unfold sourceRequests,EditRender.fresh.
   generalize (Rendering.layout c (map (fun r=>row (original r) Body) (fromString s)) 0 1).
   induction l;[reflexivity|exact IHl].
 - apply all_paint.
Qed.

(* The editor button is checked exactly when there is a target and no
   eligible non-bold unit. In particular a selected code unit participates
   even though the family chooser cannot target it. *)
Definition markedUnit u := Nat.odd (traits u).
Definition selection lo count frame_ := firstn count (skipn lo (tape frame_)).
Definition acceptsBold u :=
 match payload u with
 | Picture _ _ _ | Equation _ _=>false
 | CodeRun _=>acceptsCode (inRepair u) (fenceAt (owner u)) false false
 | _=>negb (inRepair u) end.
Definition selectedBold ink :=
 checked (any acceptsBold ink)
  (negb (any (fun u=>andb (acceptsBold u) (negb (markedUnit u))) ink)).

(* Summaries combine by union of eligible targets and intersection of
   their bits. A split between glyphs must not change a button's state. *)
Fixpoint summarize ink :=
 match ink with
 | []=>(false,true)
 | u::tail=>let '(seen,all):=summarize tail in
     if acceptsBold u then (true,andb (markedUnit u) all) else (seen,all)
 end.
Definition toolbar ink :=
 let '(seen,all):=summarize ink in checked seen all.
Theorem toolbar_exact ink : toolbar ink=selectedBold ink.
Proof.
 assert (E:summarize ink=(any acceptsBold ink,
             negb (any (fun u=>andb (acceptsBold u) (negb (markedUnit u))) ink))).
 { induction ink as [|u rest IH];[reflexivity|].
   cbn [summarize any]. rewrite IH.
   destruct (acceptsBold u),(markedUnit u);reflexivity. }
 unfold toolbar. now rewrite E.
Qed.
Theorem single_unit u :
 toolbar [u]=andb (acceptsBold u) (markedUnit u).
Proof. unfold toolbar. cbn [summarize]. destruct (acceptsBold u),(markedUnit u);reflexivity. Qed.
Theorem code_is_a_target block weight :
 checked (acceptsCode false block false false) (heavy weight 700)=true <-> 700<=weight.
Proof. destruct block;unfold heavy;apply iff_sym;apply le_bool. Qed.
