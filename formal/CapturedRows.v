(* Use one immutable history image for Qt's unit tape, the owner walk
   and the blocks compared on re-import. The style dictionary and frame
   reader describe observations, not a proof that a widget is truthful. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Selection Restriction Damage FragmentState FragmentReplay HistorySelection
 SemanticProgram SemanticChange AuthoredFormat QtSliceProgram QtSlices.
Require ReceiptProgram OwnerAcceptance OwnerPath OwnerVersions BodyProjection
 SemanticProjection ScopeBoundaries.

Definition marker paragraph b :=
 match boundary (initial b) with
 | RootBreak=>paragraph
 | OpenGrid _ _ _ _ | NextCell _ _ _ _ _=>ReceiptProgram.openFrame
 | CloseGrid=>ReceiptProgram.closeFrame
 end.
Definition edgeFor paragraph (bs:Blocks) :=
 match bs with []=>paragraph | h::_=>marker paragraph h end.
Definition characters b:=map character (letters b).
Fixpoint rawBlocks paragraph (bs:Blocks) :=
 match bs with
 | []=>[]
 | b::tail=>characters b++
            match tail with []=>[] | _::_=>edgeFor paragraph tail::rawBlocks paragraph tail end
 end.
Definition physicalCell paragraph c :=
 match c with
 | Ink x=>character x
 | Header h f=>marker paragraph (paragraphOf h f [])
 end.
Lemma physicalGlyphs p xs :
 map (physicalCell p) (map Ink xs)=map character xs.
Proof. induction xs;cbn;congruence. Qed.
Theorem same_tape p bs :
 map (physicalCell p) (skipn 1 (tape bs))=rawBlocks p bs.
Proof.
 induction bs as [|h t IH];[reflexivity|].
 cbn [tape skipn rawBlocks]. rewrite mapped_join,physicalGlyphs.
 destruct t as [|b t];[reflexivity|]. cbn [tape skipn map] in IH|-*.
 rewrite IH. now destruct b.
Qed.
Lemma extent_exact p bs : length (rawBlocks p bs)=lastUnit bs.
Proof.
 rewrite <-same_tape,ScopeBoundaries.map_length. unfold lastUnit.
 destruct (tape bs) as [|x xs];[reflexivity|]. cbn. now destruct (length xs).
Qed.

(* Actual object data is part of the history glyph. A face lookup cannot
   turn a literal U+FFFC into a formula, change TeX or relabel an image. *)
Definition actual g a :=
 let math_:=match objectData g with Equation _ _ _=>true | _=>false end in
 let image_:=match objectData g with
    Picture _ _ _ _=>true | Equation _ _ _=>true | _=>false end in
 let '(formula,displayed):=match objectData g with
    Equation t d _=>(t,d) | _=>([],false) end in
 let '(name,label,caption):=match objectData g with
    Picture u l c _=>(u,l,c) | _=>([],[],[]) end in
 attributes math_ image_ (link a) (reading a) (rubyStyle a) (target a) (title a) (css a)
   formula displayed (pointSize a) name label caption (placement a)
   (bold a) (italic a) (strike a) (underline a) (fixedPitch a)
   (foreground a) (background a) (alignment a) (overline a).

Record Dictionary:=dictionary {
 roleOf:Paragraph->Structure; inkOf:Glyph->Attributes;
 gridOf:ReceiptProgram.Owner->option OwnerPath.OwnerFrame;
 imported:ReceiptProgram.Owner->Text->OwnerPath.Contextual*Blocks
}.
Fixpoint glyphs (k:Dictionary) i gs :=
 match gs with []=>[]|g::tail=>(S i,actual g (inkOf k g))::glyphs k (S i) tail end.
Definition selectedRow k pure b e :=
 let role:=roleOf k b in row (characters b) e role (observed pure (code role) (glyphs k 0 (letters b))).
Fixpoint capture k pure p (bs:Blocks) :=
 match bs with
 | []=>[]
 | b::t=>selectedRow k pure b (edgeFor p t)::capture k pure p t end.
Definition rows k pure p bs:=map (fun r=>(data r,edge r)) (capture k pure p bs).

Lemma wire_matches k pure p bs :
 wire (rows k pure p bs)=
 match bs with []=>[]|_::_=>rawBlocks p bs++[p] end.
Proof.
 induction bs as [|b t IH];[reflexivity|].
 change (characters b++edgeFor p t::wire (rows k pure p t)=rawBlocks p (b::t)++[p]).
 rewrite IH. destruct t as [|h t];cbn [rawBlocks edgeFor]; rewrite <-!app_assoc;cbn [app];now rewrite <-!app_assoc || reflexivity.
Qed.
Theorem body_index k pure p bs :
 wholeRead p (rows k pure p bs)=map (unitAt p) (rawBlocks p bs) /\
 BodyProjection.body p (wholeRead p (rows k pure p bs))=
 BodyProjection.body p (map (unitAt p) (rawBlocks p bs)).
Proof.
 assert (E:wholeRead p (rows k pure p bs)=map (unitAt p) (rawBlocks p bs)).
 { unfold wholeRead. rewrite wire_matches. destruct bs as [|h t];[reflexivity|].
   rewrite length_app,cancel_end,keep_prefix. reflexivity. }
 rewrite E. auto.
Qed.

Fixpoint readGlyph n (xs:list Glyph) :=
 match xs,n with [] ,_=>None|h::_,0=>Some h|_::t,S j=>readGlyph j t end.

Lemma glyph_key k gs : forall i n,
 atUnit (i+n) (glyphs k i gs)=option_map (fun g=>actual g (inkOf k g))
   (readGlyph n gs).
Proof.
 induction gs as [|h t IH];intros i [|n];try reflexivity.
 - cbn [glyphs atUnit]. rewrite <-plus_n_O. assert (E:Nat.ltb i (S i)=true) by (apply le_bool,le_n).
   now rewrite E.
 - cbn [glyphs atUnit]. rewrite <-plus_n_Sm.
   rewrite less_false by apply le_bool,le_n_S,plus_left. exact (IH (S i) n).
Qed.
Definition payload g :=
 match objectData g with
 | Picture u l c _=>Some (false,u,l,c,false)
 | Equation t d _=>Some (true,t,[],[],d)
 | _=>None end.
Definition seen a :=
 if math a then Some (true,tex a,[],[],display a)
 else if AuthoredFormat.image a then Some (false,imageName a,alt a,imageTitle a,false) else None.
Lemma payload_projected k g :
 seen (actual g (inkOf k g))=payload g.
Proof. unfold actual,payload. now destruct (objectData g). Qed.

Lemma fields_determine pure verbatim x y :
 fields pure verbatim x=fields pure verbatim y ->seen x=seen y.
Proof.
 unfold seen. unfold fields. destruct (math x),(math y);
 destruct (AuthoredFormat.image x),(AuthoredFormat.image y);cbn [flag active bit negb andb];
 try discriminate;try reflexivity;
 destruct (display x),(display y);cbn [bit];intro E;injection E;intros;congruence.
Qed.
Lemma read_row k pure p bs : forall i,
 atRow i (capture k pure p bs)=option_map (fun b=>selectedRow k pure b
     (edgeFor p (skipn (S i) bs))) (readBlock bs i).
Proof.
 induction bs as [|b t IH];intros [|i];try reflexivity. exact (IH i).
Qed.
Theorem matching_payload k pure p bs other :
 sameAttributes pure (capture k pure p bs) (capture k pure p other) ->
 forall i a b,readBlock bs i=Some a ->readBlock other i=Some b ->
 characters a=characters b /\ roleOf k a=roleOf k b /\
 forall j,option_map payload (readGlyph j (letters a))=
          option_map payload (readGlyph j (letters b)).
Proof.
 intros Same i a b A B.
 pose proof (read_row k pure p bs i) as X. rewrite A in X.
 pose proof (read_row k pure p other i) as Y. rewrite B in Y.
 destruct (Same i _ _ _ _ _ _ _ _ X Y) as [T [R H]]. split;[exact T|]. split;[exact R|].
 intro j. specialize (H j). rewrite R in H. change j with (0+j) in H.
 rewrite !glyph_key in H.
 destruct (readGlyph j (letters a)) as [g|],(readGlyph j (letters b)) as [h|];
   try discriminate;try reflexivity.
 cbn [option_map] in H|-*. pose proof (f_equal (fun s:option (list (option Text))=>match s with Some z=>z|None=>[] end) H) as F. f_equal.
 now rewrite <- (payload_projected k g),<- (payload_projected k h),(fields_determine pure (code (roleOf k b)) (actual g (inkOf k g)) (actual h (inkOf k h)) F).
Qed.

(* Closed interval of block starts. The two frame sentinels of a
   paragraph replacement delimit its content from outside. *)
Fixpoint between lo hi start (bs:Blocks) :=
 match bs with
 | []=>[]
 | b::tail=>
    if Nat.ltb hi start then [] else
    let more:=between lo hi (start+blockLength b) tail in
    if Nat.leb lo start then b::more else more end.
Definition owners bs b :=
 between (if ReceiptProgram.replaces b then S (ReceiptProgram.newStart b) else ReceiptProgram.newStart b)
   (if ReceiptProgram.replaces b then ReceiptProgram.newEnd b-1 else ReceiptProgram.newEnd b) 0 bs.
Definition observe k pure p bs b:=
 OwnerAcceptance.observation (gridOf k b) (capture k pure p (owners bs b))
    (fun wire=>let '(frame,parsed):=imported k b wire in (frame,capture k pure p parsed)).
Definition binding p old now (v:ReceiptProgram.View) :=
 ReceiptProgram.viewOf
  (BodyProjection.body p (map (unitAt p) (rawBlocks p old)))
  (rawBlocks p now) (ReceiptProgram.covered v) (ReceiptProgram.retained v)
  (ReceiptProgram.lines v) (ReceiptProgram.tableAt v) (ReceiptProgram.blockAt v)
  (ReceiptProgram.successors v) (ReceiptProgram.oldGrid v) (ReceiptProgram.lineOffset v).
Definition bind k p old now (c:OwnerVersions.Command) :=
 OwnerVersions.command (binding p old now (OwnerVersions.view c))
   (observe k (OwnerVersions.pure c) p now) (OwnerVersions.exports c)
   (OwnerVersions.pure c) (OwnerVersions.route c) (OwnerVersions.rich c)
   (OwnerVersions.guards c) (OwnerVersions.correction c).
Theorem read_back k pure p bs b w :
 OwnerAcceptance.faithful pure (observe k pure p bs b) w ->
 let restored:=snd (imported k b w) in
 forall i a z,readBlock (owners bs b) i=Some a -> readBlock restored i=Some z ->
 characters a=characters z /\ roleOf k a=roleOf k z /\
 forall j,option_map payload (readGlyph j (letters a))=
          option_map payload (readGlyph j (letters z)).
Proof.
 unfold OwnerAcceptance.faithful,observe. cbn [OwnerAcceptance.readBack OwnerAcceptance.liveRows].
 destruct (imported k b w) as [frame xs]. intros [_ [_ [_ S]]].
 exact (matching_payload k pure p (owners bs b) xs (S pure)).
Qed.
Print Assumptions same_tape.
Print Assumptions body_index.
Print Assumptions read_back.

Definition contents k b:=(characters b,roleOf k b,map payload (letters b)).
Lemma all_glyphs xs ys :
 (forall j,option_map payload (readGlyph j xs)=option_map payload (readGlyph j ys)) ->
 map payload xs=map payload ys.
Proof.
 revert ys. induction xs as [|x xs IH];intros [|y ys] H;try reflexivity;
    pose proof (H 0) as K;try discriminate.
 cbn [map]. f_equal;[now injection K|]. apply IH. intro j. exact (H (S j)).
Qed.
Lemma all_blocks k bs other :
 length bs=length other ->
 (forall i a z,readBlock bs i=Some a -> readBlock other i=Some z ->
   characters a=characters z /\ roleOf k a=roleOf k z /\
   forall j,option_map payload (readGlyph j (letters a))=
            option_map payload (readGlyph j (letters z))) ->
 map (contents k) bs=map (contents k) other.
Proof.
 revert other. induction bs as [|b t IH];intros [|d u] L H;try discriminate;try reflexivity.
 destruct (H 0 b d eq_refl eq_refl) as [A [B G]].
 cbn [map]. f_equal.
 - unfold contents. now rewrite A,B,(all_glyphs _ _ G).
 - apply IH;[now injection L|]. intro i. exact (H (S i)).
Qed.
Lemma capture_length k pure p bs:length (capture k pure p bs)=length bs.
Proof. induction bs;cbn;congruence. Qed.
Theorem full_payload k pure p bs b w :
 OwnerAcceptance.faithful pure (observe k pure p bs b) w ->
 map (contents k) (owners bs b)=map (contents k) (snd (imported k b w)).
Proof.
 intro F. apply all_blocks;[|exact (read_back _ _ _ _ _ _ F)].
 unfold OwnerAcceptance.faithful,observe in F.
 cbn [OwnerAcceptance.readBack OwnerAcceptance.liveRows] in F.
 destruct (imported k b w) as [frame xs]. destruct F as [_ [H _]].
 apply (f_equal (@length _)) in H. now rewrite !ScopeBoundaries.map_length,!capture_length in H.
Qed.
Print Assumptions full_payload.

(* An equation in the history tape is necessarily an image object.
   Compute every live face from its glyph, even if a stale font dictionary
   would otherwise classify a formula as ordinary text. *)
Theorem formula_object g a : math (actual g a)=true ->AuthoredFormat.image (actual g a)=true.
Proof. unfold actual. destruct (objectData g);cbn;intuition discriminate. Qed.

Definition columns k pure b:=
 map (fun g=>fields pure (code (roleOf k b)) (actual g (inkOf k g))) (letters b).
Definition typed k pure b:=(contents k b,columns k pure b).

Lemma all_at {A B} (f:Glyph->A) (g:Glyph->B) (h:A->B)
 (xs ys:list Glyph) :
 (forall j,option_map h (option_map f (readGlyph j xs))=option_map g (readGlyph j ys)) ->
 map (fun x=>h (f x)) xs=map g ys.
Proof.
 revert ys. induction xs as [|x xs IH];intros [|y ys] H;try reflexivity;
 pose proof (H 0) as K;try discriminate.
 cbn [map]. f_equal;[now injection K|]. apply IH. intro j. exact (H (S j)).
Qed.

(* The reader can use a different format table. No native font, frame
   pointer, list ID or paint cache index may cross this comparison. *)
Lemma typed_cross k h pure p bs other :
 sameAttributes pure (capture k pure p bs) (capture h pure p other) ->
 forall i a b,readBlock bs i=Some a ->readBlock other i=Some b ->
 typed k pure a=typed h pure b.
Proof.
 intros H i a b A B.
 pose proof (read_row k pure p bs i) as X. rewrite A in X.
 pose proof (read_row h pure p other i) as Y. rewrite B in Y.
 destruct (H i _ _ _ _ _ _ _ _ X Y) as [T [R F]].
 assert (Q:forall j,
  option_map (fields pure (code (roleOf h b)))
   (option_map (fun g=>actual g (inkOf k g)) (readGlyph j (letters a)))=
  option_map (fields pure (code (roleOf h b)))
   (option_map (fun g=>actual g (inkOf h g)) (readGlyph j (letters b)))).
 { intro j. specialize (F j). rewrite R in F. change j with (0+j) in F. now rewrite !glyph_key in F. }
 unfold typed. f_equal.
 - unfold contents. rewrite T,R. f_equal. apply all_glyphs. intro j.
   specialize (Q j). destruct (readGlyph j (letters a)) as [g|],
      (readGlyph j (letters b)) as [z|];try discriminate;try reflexivity.
   cbn [option_map] in Q|-*. pose proof (f_equal (fun v:option (list (option Text))=>match v with Some x=>x|None=>[] end) Q) as G. f_equal.
   rewrite <-(payload_projected k g),<-(payload_projected h z). eapply fields_determine. exact G.
 - unfold columns. rewrite R. apply (all_at _ _ (fields pure (code (roleOf h b)))).
   intro j. specialize (Q j). destruct (readGlyph j (letters b));exact Q.
Qed.
Theorem across_dictionaries k h pure p bs other :
 length bs=length other ->
 sameAttributes pure (capture k pure p bs) (capture h pure p other) ->
 map (typed k pure) bs=map (typed h pure) other.
Proof.
 intros L H. pose proof (typed_cross _ _ _ _ _ _ H) as G.
 clear H. revert other L G. induction bs as [|a t IH];intros [|b u] E F;try discriminate;try reflexivity.
 cbn [map]. f_equal;[exact (F 0 _ _ eq_refl eq_refl)|].
 apply IH;[now injection E|]. intro i. exact (F (S i)).
Qed.
Print Assumptions across_dictionaries.

Theorem retained_columns k pure p bs b w :
 OwnerAcceptance.faithful pure (observe k pure p bs b) w ->
 map (typed k pure) (owners bs b)=map (typed k pure) (snd (imported k b w)).
Proof.
 unfold OwnerAcceptance.faithful,observe. cbn [OwnerAcceptance.readBack OwnerAcceptance.liveRows].
 destruct (imported k b w) as [frame xs]. intros [_ [H [_ S]]].
 apply (across_dictionaries k k pure p);[|exact (S pure)].
 apply (f_equal (@length _)) in H. now rewrite !ScopeBoundaries.map_length,!capture_length in H.
Qed.

(* Equality of the characters and object keys alone cannot rule out the
   simultaneous loss of backticks on both sides of a clipboard boundary. *)
Definition fixedRole verbatim a :=
 if AuthoredFormat.image a then None else Some (orb verbatim (fixedPitch a)).
Lemma fixed_required pure verbatim a b :
 fields pure verbatim a=fields pure verbatim b ->
 fixedRole verbatim a=fixedRole verbatim b.
Proof.
 unfold fixedRole,fields,flag,active.
 destruct (AuthoredFormat.image a),(AuthoredFormat.image b),verbatim;
   cbn [bit orb negb andb];try reflexivity;try discriminate.
 destruct (fixedPitch a),(fixedPitch b);cbn [bit];intuition discriminate.
Qed.
Print Assumptions retained_columns.
Print Assumptions fixed_required.
