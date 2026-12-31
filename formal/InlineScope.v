(* MD4C provides block and span events. No property of a particular
   document, font, label, style or rendering result is an axiom here.
   inlinescope.py verifies which C++ callbacks and writes implement
   the event projection. Parser recognition itself is a separate boundary. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Rendering StringEditor NativeEdit
  Selection Rank Balance Bridge InlineProgram.
Set Implicit Arguments.

(* Byte pointers converted to unsigned offsets. Before an event gets a
   source row both the byte extent and the LF-exclusive row are checked. *)
Theorem byte_owner p k size a z :
  accepted p k size a z = true <->
  0 < k /\ p+k <= size /\ a <= p /\ p < z.
Proof.
  unfold accepted,addressed,inRow,Nat.ltb.
  split.
  - destruct (Nat.leb 1 k) eqn:K, (Nat.leb p size) eqn:P,
             (Nat.leb k (size-p)) eqn:R, (Nat.leb a p) eqn:A,
             (Nat.leb (S p) z) eqn:Z;try discriminate.
    intros _. repeat split;apply le_bool; auto using add_within.
  - intros [K [R [A Z]]]. apply le_bool in K,R,A,Z.
    pose proof (leb_chain _ _ _ (le_plus p k) R) as P.
    rewrite K,P,(suffix_fits _ _ _ R),A,Z. reflexivity.
Qed.
Theorem disjoint_ownership p k total a b c d :
  b<=c -> accepted p k total a b=true -> accepted p k total c d=false.
Proof.
  intros H L. destruct (accepted p k total c d) eqn:R;[|reflexivity].
  apply byte_owner in R,L.
  destruct L as [_ [_ [_ B]]],R as [_ [_ [C _]]].
  exfalso. exact (no_cycle (trans B (trans H C))).
Qed.

(* Content already consumed by paired spans never enters Row::literal.
   On normal events an opener increments and a closer saturates at zero. *)
Fixpoint brackets (input:Text) n :=
  match input with
  | []=>n
  | u::tail=>brackets tail (bracket u n)
  end.
Lemma bracket_append s t : forall n,brackets (s++t) n=brackets t (brackets s n).
Proof.
  induction s as [|u s IH];intro n;[reflexivity|].
  cbn [app brackets]. apply IH.
Qed.
Inductive BalancedLabel : Text -> Prop :=
  | EmptyLabel : BalancedLabel []
  | PlainLabel u : u<>91 -> u<>93 -> BalancedLabel [u]
  | LinkedLabel a : BalancedLabel a -> BalancedLabel (91::a++[93])
  | NextLabel a b : BalancedLabel a -> BalancedLabel b -> BalancedLabel (a++b).
Lemma balanced_count s : BalancedLabel s -> forall n,brackets s n=n.
Proof.
  intro H. induction H as [|u A B|a H IH|a b _ L _ R];intro n.
  - reflexivity.
  - cbn [brackets]. unfold bracket.
    destruct (Nat.eqb u 91) eqn:L;[apply eqb_true in L; contradiction|].
    destruct (Nat.eqb u 93) eqn:R;[apply eqb_true in R; contradiction|reflexivity].
  - cbn [brackets]. rewrite bracket_append,IH. reflexivity.
  - now rewrite bracket_append,L,R.
Qed.
Theorem label_result a b :
  BalancedLabel a -> BalancedLabel b ->
  unfinishedLabel (brackets (a++b) 0) false=false /\
  unfinishedLabel (brackets (a++91::b) 0) false=true /\
  unfinishedLabel (brackets (a++91::b++[93]) 0) false=false.
Proof.
  intros A B. rewrite !bracket_append,!(balanced_count A).
  cbn [brackets]. rewrite bracket_append,!(balanced_count B). repeat split.
Qed.
Theorem literal_sticky s w u l r :
  literalFault s w u l r true=true /\
  (punctuation s=false -> literalFault s w u l r false=false).
Proof.
  unfold literalFault. split;[reflexivity|]. now intros H;rewrite H.
Qed.

(* Native callbacks keep a stack of frames. A child contributes the
   endpoints of its own observations to its parent at close, even when
   it contains no direct text and is composed solely of nested spans. *)
Inductive Mark := Emphasis | Strong | Strike | Underline | CodeSpan | Link | Image.
Inductive Fragment :=
  | Silent
  | Ink (physicalRow:nat)
  | Wrap (tag:Mark) (nested:Fragment)
  | Sequence (left right:Fragment).
Inductive Event := Enter (k:Mark) | Leave | Observe (i:nat).
Fixpoint events (f:Fragment) :=
  match f with
  | Silent=>[]
  | Ink i=>[Observe i]
  | Wrap k x=>Enter k :: events x ++ [Leave]
  | Sequence x y=>events x ++ events y
  end.
Definition joinBounds (a b:option Span) :=
  match b with None=>a | Some s=>includeRow a s end.
Fixpoint boundsOf (f:Fragment) :=
  match f with
  | Silent=>None
  | Ink i=>Some (i,i)
  | Wrap _ x=>boundsOf x
  | Sequence x y=>joinBounds (boundsOf x) (boundsOf y)
  end.
Definition crossing (s:option Span) :=
  match s with None=>[] | Some (a,b)=> if Nat.ltb a b then [(a,b)] else [] end.
Fixpoint expected (f:Fragment) :=
  match f with
  | Silent | Ink _=>[]
  | Wrap _ x=>expected x ++ crossing (boundsOf x)
  | Sequence x y=>expected x ++ expected y
  end.
Definition Stack := list (option Span).
Definition includeFrame (state:Stack) (s:option Span) : Stack :=
  match state with
  | []=>[]
  | parent::tail=>joinBounds parent s :: tail
  end.
Definition nativeStep (state:Stack) (out:list Span) (e:Event) :=
  match e with
  | Enter _=>(None::state,out)
  | Observe i=>(includeFrame state (Some (i,i)),out)
  | Leave=>
      match state with
      | []=>([],out)
      | None::tail=>(tail,out)
      | Some s::tail=>(includeFrame tail (Some s),closeRow s out)
      end
  end.
Fixpoint replay inputs state out :=
  match inputs with
  | []=>(state,out)
  | e::tail=>let '(s,r):=nativeStep state out e in replay tail s r
  end.
Lemma replay_append a b : forall state out,
  replay (a++b) state out=let '(s,r):=replay a state out in replay b s r.
Proof.
  induction a as [|e a IH];intros;[reflexivity|].
  cbn [app replay]. destruct (nativeStep state out e). apply IH.
Qed.
Lemma bounds_assoc a b c :
  joinBounds (joinBounds a b) c=joinBounds a (joinBounds b c).
Proof. destruct a as [[aa ab]|],b as [[ba bb]|],c as [[ca cb]|];reflexivity. Qed.
Lemma include_twice s a b :
  includeFrame (includeFrame s a) b=includeFrame s (joinBounds a b).
Proof. destruct s;[reflexivity|]. cbn [includeFrame]. now rewrite bounds_assoc. Qed.
Lemma nil_append {A} (l:list A) : l++[]=l.
Proof. induction l;simpl;auto. now rewrite IHl. Qed.
Lemma close_exact s state out :
  nativeStep (s::state) out Leave=(includeFrame state s,out++crossing s).
Proof.
  destruct s as [[a b]|];cbn [nativeStep closeRow crossing fst snd].
  - unfold closeRow. cbn [fst snd]. now destruct (Nat.ltb a b);rewrite ?nil_append.
  - rewrite nil_append. now destruct state.
Qed.
Theorem nested_callbacks f : forall state out,
  replay (events f) state out=(includeFrame state (boundsOf f),out++expected f).
Proof.
  induction f as [|i|k x IH|x L y R];intros state out;
    cbn [events boundsOf expected];rewrite ?nil_append.
  - now destruct state.
  - reflexivity.
  - cbn [replay nativeStep]. rewrite replay_append,IH.
    replace (includeFrame (None::state) (boundsOf x)) with (boundsOf x::state)
      by (destruct (boundsOf x) as [[a b]|];reflexivity).
    cbn [replay]. rewrite close_exact,app_assoc. now destruct (includeFrame state (boundsOf x)).
  - now rewrite replay_append,L,R,include_twice,app_assoc.
Qed.
Print Assumptions byte_owner.
Print Assumptions label_result.
Print Assumptions nested_callbacks.

(* The physical range of a nested span can be recovered independently
   from its flattened sequence of accepted text events. Empty children
   and arbitrary nesting cannot overwrite either endpoint. *)
Fixpoint physicalRows f : list nat :=
  match f with
  | Silent=>[]
  | Ink i=>[i]
  | Wrap _ x=>physicalRows x
  | Sequence x y=>physicalRows x++physicalRows y
  end.
Fixpoint endpoints (observed:list nat) : option Span :=
  match observed with
  | []=>None
  | i::tail=>joinBounds (Some (i,i)) (endpoints tail)
  end.
Lemma bounds_unit s : joinBounds None s=s.
Proof. destruct s as [[a b]|];reflexivity. Qed.
Lemma endpoints_append a b :
  endpoints (a++b)=joinBounds (endpoints a) (endpoints b).
Proof.
  induction a as [|i a IH];[symmetry;apply bounds_unit|].
  cbn [app endpoints]. rewrite IH. symmetry. apply bounds_assoc.
Qed.
Lemma endpoint_projection f :
  boundsOf f=endpoints (physicalRows f).
Proof.
  induction f as [|i|tag x H|x L y R];try reflexivity.
  - exact H.
  - cbn [boundsOf physicalRows]. now rewrite L,R,endpoints_append.
Qed.
Lemma first_and_last i j middle :
  endpoints (i::middle++[j])=Some (i,j).
Proof.
  cbn [endpoints]. rewrite endpoints_append.
  destruct (endpoints middle) as [[a b]|];reflexivity.
Qed.
Lemma map_concat {A B} (g:A->B) (a b:list A) :
  map g (a++b)=map g a++map g b.
Proof. induction a;cbn;[reflexivity|]. now rewrite IHa. Qed.
Theorem physical_span tag child first middle last offset :
  physicalRows child=first::middle++[last] ->
  map (movePair offset) (snd (replay (events (Wrap tag child)) [] [])) =
    map (movePair offset) (expected child) ++
       (if Nat.ltb first last then [(offset+first,offset+last)] else []).
Proof.
  intro rows. rewrite nested_callbacks.
  cbn [snd app expected]. rewrite endpoint_projection,rows,first_and_last,map_concat.
  cbn [crossing]. now destruct (Nat.ltb first last).
Qed.
Theorem no_crossing_for_one_row tag child i :
  physicalRows child=[i] ->
  snd (replay (events (Wrap tag child)) [] [])=expected child.
Proof.
  intro rows. rewrite nested_callbacks. cbn [snd expected app].
  rewrite endpoint_projection,rows. cbn [endpoints crossing joinBounds].
  assert (H:Nat.ltb i i=false) by (clear rows;induction i;[reflexivity|exact IHi]).
  now rewrite H,nil_append.
Qed.

(* A raw reference definition is a maximal run with no text callbacks.
   Its label can end on any constituent row. These rows may themselves
   contain punctuation, escaped bytes, or any number of embedded styles.
   The marker could also belong to an inline target right after its label.
   No parser-only hard break or indentation marker enters that run. *)
Fixpoint hasPair (unit:nat) (s:Text) :=
  match s with
  | []=>false
  | c::tail=>
      orb (andb (Nat.eqb c 93)
           (match tail with []=>false | d::_=>Nat.eqb d unit end))
           (hasPair unit tail)
  end.
Lemma has_pair_concat ch (prefix suffix:Text) :
  hasPair ch (prefix++93::ch::suffix)=true.
Proof.
  induction prefix as [|u prefix IH];cbn [app hasPair].
  - assert (E: Nat.eqb ch ch=true) by (induction ch;auto).
    now rewrite E.
  - rewrite IH. now destruct (andb _ _).
Qed.
Record Line := line { raw:Text; proposal:Text; ink:bool; blank:bool }.
Definition hidden l := andb (negb (ink l)) (negb (blank l)).
Fixpoint run (ls:list Line) : list Line * list Line :=
  match ls with
  | []=>([],[])
  | l::tail=>if hidden l then
      let '(batch,remaining):=run tail in (l::batch,remaining)
      else ([],ls)
  end.
Fixpoint invisible ls :=
  match ls with []=>True | l::tail=>hidden l=true /\ invisible tail end.
Lemma maximal rows rest :
  invisible rows ->
  (match rest with []=>True | l::_=>hidden l=false end) ->
  run (rows++rest)=(rows,rest).
Proof.
  induction rows as [|h t IH];intros H E.
  - destruct rest;[reflexivity|]. cbn [run app]. now rewrite E.
  - destruct H as [G H]. cbn [app run]. now rewrite G,(IH H E).
Qed.
Fixpoint labels prior (ls:list Line) :=
  match ls with
  | []=>prior
  | l::tail=>labels (orb prior (hasPair 58 (raw l))) tail
  end.
Lemma labels_keep ls : labels true ls=true.
Proof. induction ls; [reflexivity|]. cbn [labels orb]. exact IHls. Qed.
Lemma labels_anywhere l a b rest : forall prior p i e,
  labels prior (l++line (a++93::58::b) p i e::rest)=true.
Proof.
  induction l as [|h t IH]; intros;cbn [app labels raw];[|apply IH].
  rewrite has_pair_concat. destruct prior;apply labels_keep.
Qed.
Definition targetOf previous := orb (hasPair 40 previous) (hasPair 91 previous).
Definition prepared colon target l :=
  prepareRow (protectField (ink l) (blank l) colon target) (raw l) (proposal l).
Definition prepareRun previous rows :=
  map (prepared (labels false rows) (targetOf previous)) rows.
Lemma untouched rows : invisible rows -> forall c t,orb c t=true ->
  map (prepared c t) rows=map raw rows.
Proof.
  induction rows as [|l ls IH];intros H c t E;[reflexivity|].
  destruct H as [L T]. cbn [map]. rewrite (IH T c t E).
  unfold prepared,prepareRow,protectField,hiddenDefinition.
  unfold hidden in L. now rewrite E,L.
Qed.
Theorem reference_definition previous rows before after a b p i e rest :
  rows=before++line (a++93::58::b) p i e::after ->
  invisible rows ->
  (match rest with []=>True | l::_=>hidden l=false end) ->
  let '(segment,suffix):=run (rows++rest) in
  prepareRun previous segment=map raw rows /\ suffix=rest.
Proof.
  intros H I E. rewrite (maximal rows rest I E). split;[|reflexivity].
  unfold prepareRun. apply untouched;[exact I|]. now rewrite H,labels_anywhere.
Qed.
Theorem inline_target previous rows prefix suffix :
  (previous=prefix++93::40::suffix \/ previous=prefix++93::91::suffix) ->
  invisible rows -> prepareRun previous rows=map raw rows.
Proof.
  intros M I. unfold prepareRun. apply untouched;[exact I|].
  unfold targetOf. destruct M as [H|H];rewrite H,has_pair_concat;
    destruct (labels false rows);try reflexivity.
  now destruct (hasPair 40 _).
Qed.
Theorem code_or_link_break e original prepared :
  prepareRow (syntaxBreak true e true) original prepared=original.
Proof. now destruct e. Qed.
Print Assumptions physical_span.
Print Assumptions reference_definition.
Print Assumptions inline_target.

(* The code/reference and HTML/CSS masks are interpretations, never input
   to an edit. Both consume the same source coordinate. Assume no relation
   at all between the two bitmaps. In particular tags and code may overlap. *)
Record UnitMask := tagged { unit:nat; literalRegion:bool; markupRegion:bool }.
Definition syntax u := syntaxUnit (literalRegion u) (markupRegion u) (unit u).
Definition shielded := map syntax.
Definition originalUnits := map unit.
Lemma mask_line n a b :
  Nat.eqb (syntaxUnit a b n) LF = Nat.eqb n LF.
Proof.
  unfold syntaxUnit,hiddenMarker,mathToken.
  destruct (Nat.eqb n 60) eqn:E.
  - apply eqb_true in E. subst. destruct a,b;reflexivity.
  - destruct (Nat.eqb n 96) eqn:T;[apply eqb_true in T;subst;destruct a,b;reflexivity|].
    destruct (Nat.eqb n 36) eqn:F.
    + apply eqb_true in F. subst. destruct a,b;reflexivity.
    + destruct (Nat.eqb n 92) eqn:G.
      * apply eqb_true in G. subst. destruct a,b;reflexivity.
      * destruct a,b;reflexivity.
Qed.
Theorem mask_positions input :
  length (shielded input) = length (originalUnits input) /\
  map (fun c=>Nat.eqb c LF) (shielded input) =
  map (fun c=>Nat.eqb c LF) (originalUnits input).
Proof.
  unfold shielded,originalUnits.
  induction input as [|u tail [E L]];[now split|].
  cbn [map length]. rewrite E,L. unfold syntax. rewrite mask_line. now split.
Qed.
Theorem markup_never_supplies_tokens c a b :
  orb a b=true -> mathToken (syntaxUnit a b c)=false.
Proof.
  unfold syntaxUnit,hiddenMarker,mathToken.
  destruct (Nat.eqb c 36) eqn:D, (Nat.eqb c 92) eqn:B, a,b;
    cbn [andb orb];intro H;try discriminate;
    destruct (Nat.eqb c 60), (Nat.eqb c 96);try reflexivity;cbn [andb orb];now rewrite D,B.
Qed.
Theorem raw_payload before payload after :
  selected (originalUnits (before++payload++after)) (length (shielded before))
           (length (shielded payload)) = originalUnits payload.
Proof.
  rewrite (proj1 (mask_positions before)),(proj1 (mask_positions payload)).
  unfold originalUnits. rewrite !map_concat. apply copy_exact.
Qed.

(* UTF-8 lead bytes in the supplementary plane advance by two UTF-16
   units; continuation bytes never advance a second time. *)
Fixpoint advance bytes :=
  match bytes with []=>0 | (more,ch)::tail => byteStep more ch + advance tail end.
Fixpoint following (xs:Text) := match xs with
  | []=>[] | c::tail=>(true,c)::following tail end.
Lemma ignore_continuations xs suffix :
  advance (following xs++suffix)=advance suffix.
Proof. induction xs;[reflexivity|exact IHxs]. Qed.
Theorem byte_advance lead rest tail :
  advance ((false,lead)::following rest++tail) =
     (if Nat.leb 240 lead then 2 else 1)+advance tail.
Proof. cbn [advance byteStep]. now rewrite ignore_continuations. Qed.
Print Assumptions mask_positions.
Print Assumptions markup_never_supplies_tokens.
Print Assumptions raw_payload.
Print Assumptions byte_advance.

(* MD4C also uses MD_TEXT_CODE for a block. A block's ownership comes
   from the separate fence scanner, not an assumption that every matching
   callback was an inline-code event. Non-code text remains exposed even
   inside a visible link or image label. *)
Theorem exposed_tokens kind nested :
  claimed kind nested=false <-> kind=true /\ nested=true.
Proof.
  destruct kind,nested; cbn [claimed orb negb];split;intros;
    try discriminate; try (destruct H; discriminate); auto.
Qed.
Theorem no_swallowed_dollar kind nested :
  claimed kind nested=true ->
  syntaxUnit (negb (claimed kind nested)) false 36=36.
Proof. intro H. now rewrite H. Qed.
Theorem exposure_inside pos count total first endPos slash :
  accepted pos count total first endPos=true ->
  let '(leftEdge,rightEdge):=exposed first pos count slash in
  first<=leftEdge /\ leftEdge<=pos /\ pos<rightEdge /\ rightEdge<=total.
Proof.
  intro H. apply byte_owner in H. destruct H as [K [R [A Z]]].
  unfold exposed. cbn zeta.
  assert (B:pos<pos+count).
  { pose proof (plus_both (le_n pos) K) as X.
    rewrite <-plus_n_Sm,<-plus_n_O in X. exact X. }
  split.
  - destruct (Nat.ltb first pos) eqn:L, slash;cbn [andb];
      try (destruct pos; exact A).
    destruct pos as [|p]; [discriminate|].
    unfold Nat.ltb in L. apply le_bool in L. apply le_S_n in L.
    now destruct p.
  - split; [destruct pos as [|[|p]], (andb _ _);simpl;auto using le_n,le_S|].
    now split.
Qed.
Print Assumptions exposed_tokens.
Print Assumptions exposure_inside.
(* Code-cell recognition is prior to punctuation and error bits. The two
   wrapper strings and escaping substitutions are extracted from the writer;
   the reader accepts only a complete opening attribute and closing pair. *)
Require Import FenceProgram FenceLexer ScopeProgram.

Lemma consume_prefix p t : stripStart p (p++t)=Some t.
Proof.
  induction p as [|c p IH];[reflexivity|].
  cbn [app stripStart]. rewrite self_equal. exact IH.
Qed.
Lemma consume_suffix p t :
  let n:=length (p++t)-length t in
  stripStart t (skipn n (p++t))=Some [] /\ firstn n (p++t)=p.
Proof.
  cbn zeta. rewrite length_app,comm,sub_plus,drop_prefix,keep_prefix.
  split; [|reflexivity]. replace (stripStart t t) with (stripStart t (t++[]))
    by now rewrite nil_append. apply consume_prefix.
Qed.
Lemma read_language name body :
  admitted languageByte name=true -> admitted bodyByte body=true ->
  scanName (name++34::62::body)=Some (name,body).
Proof.
  intro N. induction name as [|c t IH];intro B.
  - change ((if admitted bodyByte body then Some (([]:Text),body) else None)=Some (([]:Text),body)).
    now rewrite B.
  - cbn [admitted] in N. destruct (languageByte c) eqn:C;[|discriminate].
    cbn [app scanName]. rewrite C.
    destruct (Nat.eqb c 34) eqn:Q.
    + apply eqb_true in Q; subst c;discriminate.
    + now rewrite (IH N B).
Qed.
Definition serialized name payload :=
  codeOpening++(name++34::62::payload)++codeClosing.
Theorem read_wire name payload :
  admitted languageByte name=true -> admitted bodyByte payload=true ->
  codeCell (serialized name payload)=Some(name,payload).
Proof.
  intros L R. unfold codeCell,serialized. rewrite consume_prefix.
  destruct (consume_suffix (name++34::62::payload) codeClosing) as [E F].
  cbn zeta. rewrite E,F. now apply read_language.
Qed.
Lemma language_valid t : safe t=true -> admitted languageByte t=true.
Proof.
  induction t as [|c t IH];[reflexivity|].
  cbn [safe admitted]. destruct (FenceLexer.reserved c) eqn:C;[discriminate|].
  intro R. rewrite (IH R). unfold languageByte.
  destruct (Nat.eqb c 34) eqn:A,(Nat.eqb c 60) eqn:B,(Nat.eqb c 62) eqn:D,
           (Nat.eqb c 124) eqn:F,(Nat.eqb c 13) eqn:G,(Nat.eqb c 10) eqn:H;
    try reflexivity; match goal with Q:Nat.eqb c _=true |- _=>apply eqb_true in Q;subst c;discriminate end.
Qed.
Lemma body_encoded c tail :
  admitted bodyByte (encodeCodeUnit c++tail)=admitted bodyByte tail.
Proof. do 125 (destruct c as [|c];[reflexivity|]). reflexivity. Qed.
Definition codePayload input := flat_map encodeCodeUnit input.
Lemma body_valid s : admitted bodyByte (codePayload s)=true.
Proof.
  unfold codePayload. induction s as [|c xs IH];[reflexivity|].
  cbn [flat_map]. now rewrite body_encoded.
Qed.

(* The inputs may include any unbalanced Markdown, entities, line endings,
   brackets and table punctuation. No premise requires them to be valid. *)
Theorem every_native_code_field language input broken unmatched :
  let field:=serialized (token language) (codePayload input) in
  codeCell field=Some (token language,codePayload input) /\
  ScopeProgram.literal (cellOpaque field) broken unmatched=false /\
  ScopeProgram.report true (cellOpaque field) false=false /\
  unquote (token language)=language.
Proof.
  intro field. destruct (any_language language) as [Q L].
  pose proof (read_wire _ _ (language_valid _ L) (body_valid input)) as read.
  unfold cellOpaque,field. rewrite read. repeat split;exact Q.
Qed.
Print Assumptions every_native_code_field.
(* Expand the scanner jumps into one transition per unit. The lookup
   records a past-the-end offset at equal-width backtick runs; a miss
   returns zero. It is never consulted in a quoted unit or a marker. *)
Definition startsParagraph s :=
  match stripStart paragraphMarker s with Some _=>true | None=>false end.
Fixpoint paragraphCuts (s:Text) (at_ held:nat) (next:nat->nat) :=
  match s with
  | []=>[]
  | u::tail=>
      match held with
      | S k=>paragraphCuts tail (S at_) k next
      | 0=>
        if Nat.eqb u 92 then paragraphCuts tail (S at_) 1 next else
        if Nat.eqb u 96 then paragraphCuts tail (S at_) (next at_-S at_) next else
        if startsParagraph (u::tail) then
          at_::paragraphCuts tail (S at_) (Nat.pred (length paragraphMarker)) next
        else paragraphCuts tail (S at_) 0 next
      end
  end.
Fixpoint slashPairs n : Text :=
  match n with 0=>[] | S t=>92::92::slashPairs t end.
Lemma skip_quoted_pairs n rest next :
  forall i,paragraphCuts (slashPairs n++rest) i 0 next =
           paragraphCuts rest (length (slashPairs n)+i) 0 next.
Proof.
  induction n as [|n IH];intro i;[reflexivity|].
  change (paragraphCuts (slashPairs n++rest) (S (S i)) 0 next =
          paragraphCuts rest (S (S (length (slashPairs n)+i))) 0 next).
  now rewrite IH,<-!plus_n_Sm.
Qed.
Theorem every_slash_run n rest next i :
  let cut:=length (slashPairs n)+i in
  let after:=length paragraphMarker+cut in
  paragraphCuts (slashPairs n++paragraphMarker++rest) i 0 next =
    cut::paragraphCuts rest after 0 next /\
  paragraphCuts (slashPairs n++92::paragraphMarker++rest) i 0 next =
    paragraphCuts rest (S after) 0 next.
Proof. cbn zeta. rewrite !skip_quoted_pairs. split;reflexivity. Qed.
Lemma code_consumes s rest next : forall i,
  paragraphCuts (s++rest) i (length s) next =
  paragraphCuts rest (length s+i) 0 next.
Proof.
  induction s as [|c s IH];intro i;[reflexivity|].
  cbn [app length paragraphCuts]. now rewrite IH,<-plus_n_Sm.
Qed.
Theorem code_protects_inner_marker payload rest next i :
  next i=S i+length payload ->
  paragraphCuts (96::payload++rest) i 0 next=
  paragraphCuts rest (length payload+S i) 0 next.
Proof.
  intro H. change (paragraphCuts (payload++rest) (S i) (next i-S i) next=paragraphCuts rest (length payload+S i) 0 next).
  now rewrite H,sub_plus,code_consumes.
Qed.
Print Assumptions every_slash_run.
Print Assumptions code_protects_inner_marker.
(* The reverse index stores the end of the nearest later run of each
   width. Its empty value cannot hide an unmatched tick. *)
Record Run := delimiterRun { widthOf:nat; pastRun:nat }.
Fixpoint firstMatch width (runs:list Run) : nat :=
  match runs with
  | []=>0
  | r::tail=>if Nat.eqb (widthOf r) width then pastRun r else firstMatch width tail
  end.
Fixpoint reverseNext runs : nat->nat :=
  match runs with
  | []=>fun _=>0
  | r::tail=>
      let prior:=reverseNext tail in
      fun k=>if Nat.eqb (widthOf r) k then pastRun r else prior k
  end.
Theorem first_of_width runs w : reverseNext runs w=firstMatch w runs.
Proof.
  induction runs as [|r tail IH];[reflexivity|]. cbn [reverseNext firstMatch]. now rewrite IH.
Qed.
(* A body may have arbitrary entity-looking text. For each later complete
   partner the scanner advances directly over its contents irrespective of
   any further backtick runs. *)
Theorem indexed_code_owner payload rest later width i :
  let runs:=delimiterRun width (S i+length payload)::later in
  let next:=fun at_=>if Nat.eqb at_ i then reverseNext runs width else 0 in
  paragraphCuts (96::payload++rest) i 0 next =
  paragraphCuts rest (length payload+S i) 0 next.
Proof.
  intros runs next. apply code_protects_inner_marker.
  unfold next,runs. cbn [reverseNext widthOf pastRun]. now rewrite !self_equal.
Qed.
Print Assumptions indexed_code_owner.
