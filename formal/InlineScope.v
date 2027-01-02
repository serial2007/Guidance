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

(* Content already consumed by paired spans never enters Row::literal.
   On normal events an opener increments and a closer saturates at zero. *)
Fixpoint brackets (input:Text) n :=
  match input with
  | []=>n
  | u::tail=>brackets tail (bracket u n)
  end.

Inductive BalancedLabel : Text -> Prop :=
  | EmptyLabel : BalancedLabel []
  | PlainLabel u : u<>91 -> u<>93 -> BalancedLabel [u]
  | LinkedLabel a : BalancedLabel a -> BalancedLabel (91::a++[93])
  | NextLabel a b : BalancedLabel a -> BalancedLabel b -> BalancedLabel (a++b).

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

Lemma nil_append {A} (l:list A) : l++[]=l.
Proof. induction l;simpl;auto. now rewrite IHl. Qed.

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

Lemma map_concat {A B} (g:A->B) (a b:list A) :
  map g (a++b)=map g a++map g b.
Proof. induction a;cbn;[reflexivity|]. now rewrite IHa. Qed.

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

Fixpoint labels prior (ls:list Line) :=
  match ls with
  | []=>prior
  | l::tail=>labels (orb prior (hasPair 58 (raw l))) tail
  end.

Definition targetOf previous := orb (hasPair 40 previous) (hasPair 91 previous).
Definition prepared colon target l :=
  prepareRow (protectField (ink l) (blank l) colon target) (raw l) (proposal l).
Definition prepareRun previous rows :=
  map (prepared (labels false rows) (targetOf previous)) rows.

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

(* UTF-8 lead bytes in the supplementary plane advance by two UTF-16
   units; continuation bytes never advance a second time. *)
Fixpoint advance bytes :=
  match bytes with []=>0 | (more,ch)::tail => byteStep more ch + advance tail end.
Fixpoint following (xs:Text) := match xs with
  | []=>[] | c::tail=>(true,c)::following tail end.

(* MD4C also uses MD_TEXT_CODE for a block. A block's ownership comes
   from the separate fence scanner, not an assumption that every matching
   callback was an inline-code event. Non-code text remains exposed even
   inside a visible link or image label. *)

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

(* A body may have arbitrary entity-looking text. For each later complete
   partner the scanner advances directly over its contents irrespective of
   any further backtick runs. *)
