(* Scan the entire physical source with one shared four-way cache.
   Field gaps account for the actual padding, pipes and separators.
   No field gets to supply its own callback tape, start or cache. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Bridge Selection Restriction Damage Reload ScopeBoundaries InlineProgram InlineScope
 MathProgram MathScope MathKernel SourceLex SourceMarkup FormulaWriterProgram
 FormulaReceiptsProgram FormulaReceipts DelimiterCompetition CellShieldProgram
 CellShield SearchState FormulaFields ReceiptOrder.
Require SeamReparse CallbackProgram ParserBytes HtmlProgram LocationLoop DelimiterCuts.

Fixpoint quiet (s:Text) :Prop:=match s with
 | []=>True | c::t=>(forall y,openMath c y=false) /\ quiet t end.
Lemma silent w:quiet (originalUnits w) ->forall fuel base raw,
 reference fuel base raw (shielded w)=[].
Proof.
 induction w as [|[c a b] t IH];intros Q [|n] i raw;try reflexivity.
 destruct Q as [H Q].
 assert (K:forall y,openMath (syntaxUnit a b c) y=false).
 { intro y. destruct (openMath _ _) eqn:E;[|reflexivity].
   destruct (literal_unchanged _ _ _ _ E) as [D _]. now rewrite D,H in E. }
 assert (N:Nat.eqb (syntaxUnit a b c) 92=false).
 { specialize (K 40). unfold openMath in K.
   destruct (Nat.eqb _ 92);[destruct (Nat.eqb _ 36);discriminate|reflexivity]. }
 set (s:=syntaxUnit a b c::shielded t).
 assert (U:issue raw s=None).
 { unfold issue. cbv zeta.
   pose proof (nonmath (syntaxUnit a b c) (peek (shielded t)) (K _)) as B.
   change (leading (peek s) (peek (skipn 1 s)) (opens s)<>MathStart) in B.
   fold (opens s). destruct (leading _ _ _);try reflexivity;contradiction. }
 change (reference (S n) i raw s=[]).
 cbn [reference]. fold s. rewrite U.
 assert (T:used s None=1).
 { change (skipUnit (syntaxUnit a b c::shielded t)=1).
   unfold skipUnit,plainStep,quotesNext. cbn [peek]. now rewrite K,N. }
 rewrite T. apply IH,Q.
Qed.
Definition blankLane read xs rest tail gapText :=
 lane false gapText
  (selected (projected read (xs++rest) tail) (length (flat_map original xs)) (length gapText)).
Lemma no_gap read xs rest tail g suffix base :
 syntaxRow (xs++rest) tail=flat_map prepared xs++g++suffix ->
 quiet g ->
 let l:=blankLane read xs rest tail g in
 length (syntaxData l)=length g /\ events base l=[].
Proof.
 intros E Q l. set (w:=SeamReparse.window read (syntaxRow (xs++rest) tail)
      (length (flat_map original xs)) (length g)).
 destruct (window_read read (xs++rest) tail (length (flat_map original xs)) (length g)) as [X Y].
 fold w in X,Y. rewrite E,<-aligned,copy_exact in X.
 unfold l,events,blankLane. cbn [syntaxData SearchState.opaque rawData].
 rewrite <-Y. split.
 - unfold shielded. rewrite map_length. unfold originalUnits in X.
   now rewrite <- (map_length unit w),X.
 - apply silent. now rewrite X.
Qed.

Fixpoint partition read xs rest tail:list Lane:=
 match rest with
 | []=>[blankLane read xs [] tail tail]
 | f::t=>blankLane read xs (f::t) tail (gap f)::segment read xs f t tail::
           partition read (xs++[f]) t tail end.
Fixpoint separated (fs:list Field) tail:Prop:=match fs with
 | []=>quiet tail |f::t=>quiet (gap f) /\ body f<>[] /\ separated t tail end.
Lemma next_rank xs f:
 length (flat_map original (xs++[f]))=length (earlier xs f)+length (body f).
Proof. unfold earlier. rewrite concat. cbn [flat_map]. unfold original. now rewrite append_nil,!length_app,assoc. Qed.
Lemma gap_rank read xs f t tail:
 quiet (gap f) ->
 let start:=length (flat_map original xs) in
 let l:=blankLane read xs (f::t) tail (gap f) in
 stopAt start l=length (earlier xs f) /\ events start l=[].
Proof.
 intros Q start l. destruct (no_gap read xs (f::t) tail (gap f)
   (painted f++syntaxRow t tail) start) as [B H];try assumption.
 - rewrite (proj2 (row_at xs f t tail)). unfold physical. now rewrite <-app_assoc.
 - split;[unfold stopAt,l,earlier,start;now rewrite B,length_app|exact H].
Qed.
Lemma tail_rank read xs tail:
 quiet tail ->
 let l:=blankLane read xs [] tail tail in
 length (syntaxData l)=length tail /\ events (length (flat_map original xs)) l=[].
Proof.
 intro Q. apply (no_gap read xs [] tail tail []);[unfold syntaxRow;now rewrite !append_nil|assumption].
Qed.

Theorem footprint read fs tail:forall xs,separated fs tail ->
 extent (partition read xs fs tail)=length (row fs tail).
Proof.
 induction fs as [|f t IH];intros xs Q.
 - change (length (syntaxData (blankLane read xs [] tail tail))+0=length tail).
   rewrite <-plus_n_O. exact (proj1 (tail_rank read xs tail Q)).
 - destruct Q as [G [_ T]]. cbn [partition extent].
   rewrite (IH _ T),segment_length.
   pose proof (proj1 (gap_rank read xs f t tail G)) as L.
   unfold stopAt,earlier in L. rewrite length_app in L.
   assert (X:forall a b c,a+b=a+c -> b=c).
   { induction a;intros b c E;[exact E|]. now apply IHa,eq_add_S. }
   rewrite (X _ _ _ L). unfold row. cbn [flat_map]. unfold original.
   now rewrite !length_app,!assoc.
Qed.
Definition receipts read fs tail :=
 actual (partition read [] fs tail) (fun _=>0) 0.
Theorem ordered_row read fs tail:separated fs tail ->
 ordered 0 (length (row fs tail)) (receipts read fs tail).
Proof.
 intro S. rewrite <- (footprint read fs tail [] S).
 exact (actual_order (partition read [] fs tail) 0 (fun _=>0) (fun _ _=>le_n _)).
Qed.
Lemma joined {A} (x:A) l r:
 DelimiterCuts.In x (l++r) ->DelimiterCuts.In x l \/ DelimiterCuts.In x r.
Proof. induction l;cbn [app DelimiterCuts.In];tauto. Qed.

Lemma locate read fs tail p r:forall xs,separated fs tail ->
 DelimiterCuts.In (p,r) (uncached (partition read xs fs tail) (length (flat_map original xs))) ->
 exists before f rest,xs++fs=before++f::rest /\
 DelimiterCuts.In (p,r) (events (length (earlier before f)) (segment read before f rest tail)).
Proof.
 induction fs as [|f t IH];intros xs Q H.
 - cbn [partition uncached] in H. rewrite (proj2 (tail_rank read xs tail Q)) in H. contradiction.
 - destruct Q as [G [_ T]]. destruct (gap_rank read xs f t tail G) as [A B].
   cbn [partition uncached] in H. rewrite A,B in H. cbn [app] in H.
   destruct (joined _ _ _ H) as [L|R].
   + exists xs,f,t. auto.
   + unfold stopAt in R. rewrite segment_length,<-next_rank in R.
     destruct (IH _ T R) as [z [v [u [E K]]]].
     exists z,v,u. rewrite <-app_assoc in E. exact (conj E K).
Qed.
Definition Owned read fs tail p r :=
 exists before f rest pre c t d data suffix,
 fs=before++f::rest /\
 p=length (earlier before f)+length pre /\ body f=pre++c::t /\
 p+width r<=length (earlier before f)+length (body f) /\
 gated read (syntaxRow fs tail) p c /\
 payload r=decodePayload (trim data) /\
 DelimiterCuts.complete (LocationLoop.object p (p+width r)) (row fs tail)
   (earlier before f++pre) (candidate d (displayed r) data) (suffix++row rest tail).
Theorem one_tape read fs tail p r:
 separated fs tail -> ParserBytes.bounded (row fs tail) ->
 DelimiterCuts.In (p,r) (receipts read fs tail) ->
 Owned read fs tail p r.
Proof.
 intros Q W H. unfold receipts in H.
 rewrite many in H by (intros d m;constructor).
 destruct (locate read fs tail p r [] Q H) as [xs [f [rest [E K]]]].
 change (fs=xs++f::rest) in E. subst fs.
 assert (C:Cold (length (earlier xs f)) (fun _=>0)) by (intros d m;apply le_0_n).
 destruct (search_to_cut read xs f rest tail (fun _=>0) p r W C)
   as [pre [c [t [d [data [suffix T]]]]]].
 - rewrite many by exact C. cbn [uncached]. now rewrite append_nil.
 - exists xs,f,rest,pre,c,t,d,data,suffix. auto.
Qed.
Print Assumptions ordered_row.
Print Assumptions one_tape.

Lemma occurs {A} (x:A) l r:DelimiterCuts.In x (l++x::r).
Proof. induction l;[now left|now right]. Qed.
Definition Agenda read fields tail :=
 let all:=receipts read fields tail in
 ordered 0 (length (row fields tail)) all /\
 forall p r,DelimiterCuts.In (p,r) all ->
   Owned read fields tail p r /\
   (forall q t,DelimiterCuts.In (q,t) all -> p<=q -> q<p+width r -> q=p /\ t=r).
Theorem complete_row read fs tail :
 separated fs tail -> ParserBytes.bounded (row fs tail) -> Agenda read fs tail.
Proof.
 intros Q W. unfold Agenda. cbv zeta. set (all:=receipts read fs tail). pose proof (ordered_row read fs tail Q) as O. fold all in O.
 split;[exact O|]. intros p r H. split;[exact (one_tape _ _ _ _ _ Q W H)|].
 destruct (member _ _ _ H) as [x [y E]]. rewrite E in O|-*.
 intros q t I L R. destruct (exclusive _ _ _ _ _ _ _ _ O I L R) as [X [Y _]]. auto.
Qed.

(* The replacement is arbitrary. In particular it may be empty or
   expose a different opener on the far side of the old closing pair.
   The new fields need not have the old count, width or coordinates. *)
Theorem replace_at read fs tail before p r after value :
 separated fs tail -> ParserBytes.bounded (row fs tail) ->
 receipts read fs tail=before++(p,r)::after ->
 let raw:=row fs tail in let fresh:=splice raw p (width r) value in
 exists front d tex rest,
   p=length front /\ payload r=decodePayload (trim tex) /\
   selected raw p (width r)=candidate d (displayed r) tex /\
   fresh=front++value++rest /\
   splice fresh p (length value) (candidate d (displayed r) tex)=raw /\
   SeamReparse.Reparsed read fresh /\
   (forall next ending,row next ending=fresh -> separated next ending ->
     ParserBytes.bounded fresh -> Agenda read next ending) /\
   (forall q t,DelimiterCuts.In (q,t) (receipts read fs tail) ->
     p<=q -> q<p+width r ->q=p /\ t=r).
Proof.
 intros Q W E raw fresh.
 destruct (complete_row read fs tail Q W) as [O A].
 assert (I:DelimiterCuts.In (p,r) (receipts read fs tail)) by (rewrite E;apply occurs).
 destruct (A p r I) as [H U].
 destruct H as [xs [f [more [pre [c [t [d [tex [suffix
    [_ [P [_ [_ [_ [V [F [_ [Y Z]]]]]]]]]]]]]]]]]].
 pose proof (Z value) as [R B].
 rewrite E in O. destruct (slot _ _ _ _ _ _ O) as [_ [L _]].
 assert (X:DelimiterCuts.extent (LocationLoop.object p (p+width r))=width r).
 { unfold DelimiterCuts.extent. cbn [LocationLoop.object LocationLoop.first LocationLoop.last].
   rewrite DelimiterCuts.past_positive;[apply sub_plus|].
   intros K. assert (M:0<p+width r).
   { rewrite comm. exact (trans L (plus_left _ _)). }
   rewrite K in M. exact (no_cycle M). }
 rewrite X in Y,R,B. cbn [LocationLoop.object LocationLoop.first] in Y,R,B.
 exists (earlier xs f++pre),d,tex,(suffix++row more tail).
 split;[now rewrite length_app|]. split;[exact V|]. split;[exact Y|].
 split;[exact R|]. split;[exact B|]. split;[apply SeamReparse.rebuilt|].
 split;[intros next ending J S D;apply complete_row;[assumption|now rewrite J]|exact U].
Qed.
Print Assumptions complete_row.
Print Assumptions replace_at.
