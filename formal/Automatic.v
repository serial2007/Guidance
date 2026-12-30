(* A literal escape is consumed as ONE visible unit. Its backslash
   never enters the delimiter recognizer. This property must hold before
   converting a pending prefix, also when the pane saved between keys. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Operations Rendering StringEditor NativeEdit
  Rank Balance NativeRank Restriction MarkupProgram.
Set Implicit Arguments.

Definition between low high x := andb (Nat.leb low x) (Nat.leb x high).
Definition special x :=
  andb (between 33 126 x)
    (negb (orb (between 48 57 x) (orb (between 65 90 x) (between 97 122 x)))).

(* Split the domain only at range boundaries. Every argument, including
   all non-ASCII code units, is covered without listing Markdown symbols. *)
Lemma classify ch : punctuation ch=special ch.
Proof.
  unfold punctuation,special,between.
  do 127 (destruct ch as [|ch];[reflexivity|]).
  reflexivity.
Qed.
Definition quote x : Text := if special x then 92::[x] else [x].
Fixpoint readLiteral (s:Text) :=
  match s with
  | []=>[]
  | x::rest=>match rest with
    | []=>[x]
    | y::tail=>if andb (Nat.eqb x 92) (punctuation y)
       then y::readLiteral tail else x::readLiteral rest
    end
  end.
Lemma one x right : readLiteral (quote x++right)=x::readLiteral right.
Proof.
  unfold quote. destruct (special x) eqn:H.
  - cbn [app readLiteral]. rewrite classify,H. reflexivity.
  - assert (E:Nat.eqb x 92=false).
    { destruct (Nat.eqb x 92) eqn:Q;[|reflexivity]. apply eqb_true in Q. subst. discriminate. }
    destruct right as [|y tail];[reflexivity|]. cbn [app readLiteral]. now rewrite E.
Qed.
Theorem literal_prefix any right :
  readLiteral (flat_map quote any++right)=any++readLiteral right.
Proof.
  induction any as [|x xs IH];[reflexivity|].
  cbn [flat_map]. rewrite <-app_assoc,one,IH. reflexivity.
Qed.
Theorem literal_roundtrip any : readLiteral (flat_map quote any)=any.
Proof.
  pose proof (literal_prefix any []) as X. cbn [readLiteral] in X.
  assert (A:forall xs:Text,xs++[]=xs) by (induction xs;cbn [app];auto; now f_equal).
  now rewrite !A in X.
Qed.
Print Assumptions literal_roundtrip.

(* The writer chooses whether a punctuation mark needs escaping by
   context. A backslash itself is always quoted in literal text. *)
Definition spell (needed:bool) x :=
  if orb (Nat.eqb x 92) (andb needed (punctuation x)) then 92::[x] else [x].
Lemma emitted needed x right :
  readLiteral (spell needed x++right)=x::readLiteral right.
Proof.
  unfold spell. destruct (Nat.eqb _ _) eqn:S.
  - apply eqb_true in S. subst. reflexivity.
  - cbn [orb]. destruct (punctuation x) eqn:P,needed;cbn [andb].
    + cbn [app readLiteral]. rewrite P. reflexivity.
    + destruct right;[reflexivity|]. cbn [app readLiteral]. now rewrite S.
    + destruct right;[reflexivity|]. cbn [app readLiteral]. now rewrite S.
    + destruct right;[reflexivity|]. cbn [app readLiteral]. now rewrite S.
Qed.

Definition encode (xs:list (bool*nat)) :=
  flat_map (fun p=>spell (fst p) (snd p)) xs.
Theorem arbitrary_spelling xs right :
  readLiteral (encode xs++right)=map (@snd bool nat) xs++readLiteral right.
Proof.
  unfold encode. induction xs as [|[n x] rest IH];[reflexivity|].
  cbn [flat_map map fst snd]. rewrite <-app_assoc,emitted,IH. reflexivity.
Qed.
(* A boundary before an escaped glyph belongs BEFORE both its units.
   Splitting a run in the middle must not let a previous backslash
   become part of the next user's input. *)
Theorem literal_insert pre inserted post :
  let old:=encode pre++encode post in
  let next:=splice old (length (encode pre)) 0 (encode inserted) in
  next=encode pre++encode inserted++encode post /\
  readLiteral next=map (@snd bool nat) (pre++inserted++post).
Proof.
  cbn zeta. unfold splice. rewrite keep_prefix,<-plus_n_O,drop_prefix.
  split;[reflexivity|]. rewrite !arbitrary_spelling.
  assert (Z:readLiteral (encode post)=map (@snd bool nat) post).
  { pose proof (arbitrary_spelling post []) as H. cbn [readLiteral] in H.
    assert (A:forall xs:Text,xs++[]=xs) by (induction xs;cbn [app];auto;now f_equal).
    now rewrite !A in H. }
  rewrite Z. unfold encode. induction pre;cbn [map app];[|now f_equal].
  induction inserted;cbn [map app];[reflexivity|now f_equal].
Qed.
Print Assumptions literal_insert.

(* Actual commands may have nested notifications. No edit can be
   acknowledged between issuing a pending token and consuming its
   old history, even when the same spelling appears at the same rank. *)
Definition suffix (pre typed:Text) := pre++typed.
Definition canConsume at_ expected width col owner live matches :=
  consecutive at_ expected width col owner live matches.
Theorem receipt pos prev width col same valid matches :
  canConsume pos prev width col same valid matches=true <->
  same=true /\ valid=true /\ matches=true /\ pos=prev /\ 0<width /\ width<=col.
Proof.
  unfold canConsume,consecutive. split.
  - intros H. apply Damage.andb_iff in H as [H L]. apply Damage.andb_iff in H as [H W].
    apply Damage.andb_iff in H as [H E]. apply Damage.andb_iff in H as [H M].
    apply Damage.andb_iff in H as [A B]. apply eqb_true in E.
    apply le_bool in L,W. repeat split;auto.
  - intros [A [B [M [E [W L]]]]]. apply le_bool in W,L.
    unfold Nat.ltb. now rewrite A,B,M,E,self_equal,W,L.
Qed.
Theorem consume_span earlier line marker later_ replacement expected same valid matches :
  let pos:=length ((earlier++line)++marker) in
  canConsume pos expected (length marker) (length (line++marker)) same valid matches=true ->
  let old:=(earlier++line)++marker++later_ in
  splice old (pos-length marker) (length marker) replacement=
    (earlier++line)++replacement++later_ /\
  length earlier<=pos-length marker /\ valid=true /\ same=true /\ pos=expected.
Proof.
  intro pos. intro H. apply receipt in H. destruct H as [A [B [M [E [W L]]]]]. cbn zeta.
  assert (Z:pos-length marker=length (earlier++line)).
  { unfold pos. rewrite length_app, StringEditor.comm,sub_plus. reflexivity. }
  rewrite Z,write_exact. rewrite (length_app earlier line).
  repeat split;auto using plus_left.
Qed.
Theorem whole_edge block table last finalRow :
  fenceAtCaret block table last finalRow=true <->
    last=true /\ ((block=true /\ finalRow=true) \/ (block=false /\ table=false)).
Proof. destruct block,table,last,finalRow;cbn;intuition discriminate. Qed.
(* Appending a new block calls EndOfBlock. This must not move the
   insertion across one single surviving character of the suffix. *)
Theorem end_is_caret (left right:Text) block table finalRow :
  fenceAtCaret block table (Nat.eqb (length right) 0) finalRow=true ->
  right=[] /\ length (left++right)=length left.
Proof.
  intro H. apply whole_edge in H as [H _]. destruct right;[now rewrite length_app,<-plus_n_O|discriminate].
Qed.
Print Assumptions consume_span.
Print Assumptions end_is_caret.

Require Import CommandProgram.
Theorem block_preserves_right left prefix right :
  removePrefix (left++prefix++right) (length left) (length (left++prefix))=left++right.
Proof.
  unfold removePrefix. rewrite length_app,sub_plus,write_exact. reflexivity.
Qed.
Theorem emphasis_scope (left opening middle closing right:Text) ch :
  let head:=(left++opening)++middle in
  let typed:=head++(closing++[ch])++right in
  let s:=(head++closing)++right in
  let width:=S (length closing) in
  length opening=width ->
  emphasize s (length left) (length head) width (length (head++closing)) ch =
    (typed,left++middle++right,length left,length (left++middle)).
Proof.
  intros head typed s width W. unfold emphasize,s,typed. rewrite empty_owner.
  rewrite <- (app_assoc head closing ([ch]++right)),(app_assoc closing).
  replace (S (length (head++closing))-length head) with (length (closing++[ch])).
  2: { rewrite !length_app. cbn [length]. rewrite plus_n_Sm,sub_plus.
       now rewrite <-plus_n_Sm,<-plus_n_O. }
  rewrite write_exact. cbn [app]. unfold head.
  rewrite <- (app_assoc (left++opening) middle right),<- (app_assoc left opening (middle++right)).
  rewrite sub_plus,<-W,write_exact. cbn [app].
  rewrite !length_app.
  assert (E:length left+length opening+length middle-length opening=length left+length middle).
  { rewrite (comm (length left) (length opening)),<-assoc. apply sub_plus. }
  now rewrite E.
Qed.
Print Assumptions block_preserves_right.
Print Assumptions emphasis_scope.

(* Between blocks the input contains structural separator lines, with
   another line for each explicitly empty paragraph. At a frame edge Qt
   can already supply one. Leading blank paragraphs have no predecessor. *)
Definition implicitEdges leftmost priorFrame nextFrame :=
  match leftmost,priorFrame,nextFrame with
  | true,_,false=>0
  | false,true,false=>2
  | _,_,_=>1
  end.
Theorem paragraph_inverse a b c count :
  additional (implicitEdges a b c+count) (reserved a b c)=count.
Proof.
  assert (H:reserved a b c=implicitEdges a b c) by (now destruct a,b,c).
  unfold additional. now rewrite H,le_plus,sub_plus.
Qed.
Theorem no_extra_row a b c n : n<=implicitEdges a b c ->
  additional n (reserved a b c)=0.
Proof.
  assert (H:reserved a b c=implicitEdges a b c) by (now destruct a,b,c).
  intro K. unfold additional. rewrite H.
  destruct (Nat.leb _ _) eqn:G;[|reflexivity]. apply le_bool in G.
  apply (both_way K) in G. rewrite G.
  generalize (implicitEdges a b c). intro m. induction m;auto.
Qed.
Print Assumptions paragraph_inverse.

(* A saved undo stack may be used only while its exact ticket is live.
   Redraw and observing an intermediate spelling do not consume it. *)
Section Pending.
Variable History:Type.
Record Pending := held { document:nat; point:nat; marker:Text; saved:History }.
Inductive Event := View | Change | Leave | Attach.
Definition step ticket event : option Pending :=
  match event with View=>ticket | Change | Leave | Attach=>None end.
Fixpoint process ticket events :=
  match events with []=>ticket | h::t=>process (step ticket h) t end.
Definition resume ticket owner pos col unselected suffix :=
  match ticket with
  | Some t=>
    if consecutive pos (point t) (length (marker t)) col
         (Nat.eqb owner (document t)) unselected suffix
    then Some (saved t) else None
  | None=>None
  end.
Fixpoint views events :=
  match events with []=>true | View::rest=>views rest | _=>false end.
Lemma dropped events : process None events=None.
Proof. induction events;[reflexivity|]. now destruct a. Qed.
Lemma kept ticket events :
  process (Some ticket) events=if views events then Some ticket else None.
Proof.
  induction events as [|e es H];[reflexivity|].
  destruct e;cbn [process step views];auto using dropped.
Qed.
Theorem exact_history t events owner pos col unselected suffix history :
  resume (process (Some t) events) owner pos col unselected suffix=Some history <->
  views events=true /\ owner=document t /\ pos=point t /\ unselected=true /\
  suffix=true /\ 0<length (marker t) /\ length (marker t)<=col /\ history=saved t.
Proof.
  rewrite kept. destruct (views events);[|split;[discriminate|intros [E _];discriminate]].
  cbn [resume]. unfold canConsume in *.
  pose proof (receipt pos (point t) (length (marker t)) col (Nat.eqb owner (document t))
        unselected suffix) as H. unfold canConsume in H. split.
  - destruct (consecutive _ _ _ _ _ _ _) eqn:K;[|discriminate]. intros [= <-].
    destruct (proj1 H eq_refl) as [D [U [S [P [W L]]]]]. apply eqb_true in D. auto 10.
  - intros [_ [D [P [U [S [W [L R]]]]]]].
    assert (M:Nat.eqb owner (document t)=true) by (now rewrite D,self_equal).
    rewrite (proj2 H (conj M (conj U (conj S (conj P (conj W L)))))). now rewrite R.
Qed.
End Pending.
Print Assumptions exact_history.
