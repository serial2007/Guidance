(* Physical input is a list of UTF-16 units. ContainerProgram comes from
   the Clang AST of InlineContext::scan and the tight-list Reader gates.
   A level of zero denotes a quote. A positive level is a content column
   relative to its parent, not an offset into the source. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering Rank Balance FenceProgram FenceLexer ContainerProgram.
Set Implicit Arguments.

Definition suffixOf (s t:Text) := exists l:Text, s=l++t.
Lemma sameSuffix s : suffixOf s s.
Proof. exists []. reflexivity. Qed.
Lemma dropSuffix n s : suffixOf s (skipn n s).
Proof. exists (firstn n s). symmetry. apply take_drop. Qed.
Lemma composeSuffix a b c : suffixOf a b -> suffixOf b c -> suffixOf a c.
Proof.
  intros [l E] [r F]. exists (l++r). now rewrite E,F,app_assoc.
Qed.
Lemma quote_drops q p : quote q=Some p ->
  exists c l, pendingText q=c::l++pendingText p.
Proof.
  destruct q as [s base extra]. unfold quote. cbn [pendingText spare].
  destruct (deep s extra);[discriminate|].
  destruct (quoteLength s) as [|n] eqn:N;[discriminate|].
  intro H. injection H as H. subst p. destruct s as [|c xs];[discriminate|].
  exists c,(firstn n xs). cbn [skipn pendingText]. now rewrite take_drop.
Qed.
Lemma child_drops q k p : child q=Some (k,p) ->
  exists c l, pendingText q=c::l++pendingText p.
Proof.
  unfold child. destruct (quote q) as [r|] eqn:Q.
  - intro H. injection H as A B. subst p. now apply quote_drops.
  - remember (pendingText q) as s.
    remember (countSpaces 3 s) as n.
    destruct (listLength (skipn n s)) as [|w] eqn:W;[discriminate|].
    intro H. injection H as A B. subst p.
    destruct s as [|x xs];[subst n;discriminate|].
    exists x,(firstn (n+w) xs). cbn [pendingText]. rewrite <-plus_n_Sm.
    cbn [skipn]. now rewrite take_drop.
Qed.

(* Fuel in Rocq is a structural termination measure only. The C++ loop
   never stops early: every successful extension consumes a real unit. *)
Lemma descend_terminal fuel q :
  length (pendingText q)<=fuel ->
  child (snd (descend fuel q))=None.
Proof.
  revert q. induction fuel as [|n IH]; intros q L.
  - cbn [descend snd]. destruct (child q) as [[k p]|] eqn:E; [|reflexivity].
    destruct (child_drops q E) as [c [l F]]. rewrite F in L. inversion L.
  - cbn [descend]. destruct (child q) as [[k p]|] eqn:E; [|exact E].
    destruct (child_drops q E) as [c [l F]]. rewrite F in L.
    cbn [length] in L. apply le_S_n in L. rewrite length_app in L.
    assert (S:length (pendingText p)<=length l+length (pendingText p)).
    { clear L F. induction l;[constructor|now apply le_S]. }
    specialize (IH p (trans S L)).
    now destruct (descend n p) as [path z].
Qed.
Lemma descend_suffix fuel q :
  suffixOf (pendingText q) (pendingText (snd (descend fuel q))).
Proof.
  revert q. induction fuel as [|n IH]; intro q;[apply sameSuffix|].
  cbn [descend]. destruct (child q) as [[k p]|] eqn:E;[|apply sameSuffix].
  specialize (IH p). destruct (descend n p) as [path z].
  eapply composeSuffix;[|exact IH].
  destruct (child_drops q E) as [c [l F]]. exists (c::l). exact F.
Qed.
Lemma item_suffix base width col s p :
  indentItem base width col s=Some p -> suffixOf s (pendingText p).
Proof.
  revert col. induction s as [|x xs IH]; intros col H; cbn [indentItem] in H.
  - injection H as H. subst. apply sameSuffix.
  - destruct (Nat.ltb col width).
    + destruct (horizontal x);[|discriminate].
      destruct (IH _ H) as [l E]. exists (x::l). now rewrite E.
    + injection H as H. subst. apply sameSuffix.
Qed.
Lemma follow_suffix width q p :
  follow width q=Some p -> suffixOf (pendingText q) (pendingText p).
Proof.
  destruct width as [|w];cbn [follow].
  - intro H. destruct (quote_drops q H) as [c [l E]]. exists (c::l). exact E.
  - apply item_suffix.
Qed.
Lemma stay_suffix levels q :
  suffixOf (pendingText q) (pendingText (position (stay levels q))).
Proof.
  revert q. induction levels as [|w ws IH];intro q;[apply sameSuffix|].
  cbn [stay]. destruct (follow w q) as [p|] eqn:E;[|apply sameSuffix].
  eapply composeSuffix;[apply (follow_suffix w q E)|apply IH].
Qed.
Theorem payload_suffix ctx s :
  suffixOf s (pendingText (body (scan ctx s))).
Proof.
  unfold scan. eapply composeSuffix;[exact (stay_suffix (parents ctx) (pos s 0 0))|].
  destruct (if complete _ then _ else _) as [m|];[apply sameSuffix|].
  unfold freshScope. remember (position _) as q.
  pose proof (descend_suffix (length (pendingText q)) q) as H.
  destruct (descend _ _) as [added z]. destruct (token z);exact H.
Qed.
Lemma sub_tail a b : (a+b)-b=a.
Proof.
  induction b;[now rewrite <-plus_n_O;destruct a|].
  now rewrite <-plus_n_Sm.
Qed.
Theorem source_partition ctx s :
  let o:=scan ctx s in
  prefixLength s o <= length s /\
  firstn (prefixLength s o) s ++ pendingText (body o) = s.
Proof.
  intro o. destruct (payload_suffix ctx s) as [l E]. fold o in E.
  unfold prefixLength. rewrite E, length_app, sub_tail.
  split;[apply plus_left|now rewrite keep_prefix].
Qed.
Print Assumptions source_partition.

(* A tab expands by one through four columns. At most three columns
   survive a list marker, even after crossing several nested ancestors. *)
Lemma subtract_le x y : x-y <= x.
Proof.
  revert y. induction x;intros [|y];try constructor.
  apply IHx.
Qed.
Lemma until n base k : n<=base+k -> n-base<=k.
Proof.
  revert n. induction base;intros [|n] H;auto using le_0_n.
  cbn. apply IHbase. now apply le_S_n.
Qed.
Lemma plus_assoc a b c : a+(b+c)=(a+b)+c.
Proof. induction a;[reflexivity|now cbn;rewrite IHa]. Qed.
Lemma column_limit base col ch :
  nextColumn (base+col) ch-base<=col+4.
Proof.
  apply until. rewrite plus_assoc. unfold nextColumn.
  destruct (Nat.eqb ch 9);[apply subtract_le|].
  apply plus_both;auto using le_n,le_S.
Qed.
Lemma item_carry base width col s p :
  col<=width+3 -> indentItem base width col s=Some p -> spare p<=3.
Proof.
  revert col. induction s as [|x xs IH];intros col L H;cbn [indentItem] in H.
  - injection H as H. subst. apply until;exact L.
  - destruct (Nat.ltb col width) eqn:C.
    + destruct (horizontal x);[|discriminate].
      eapply IH;[|exact H]. eapply trans;[apply column_limit|].
      unfold Nat.ltb in C. apply le_bool in C.
      rewrite <-plus_n_Sm. exact (plus_both C (le_n 3)).
    + injection H as H. subst. apply until;exact L.
Qed.
Lemma quote_resets q p : quote q=Some p -> spare p=0 /\ column p=0.
Proof.
  unfold quote. destruct (deep _ _);[discriminate|].
  destruct (quoteLength _);[discriminate|]. intro H. injection H as H. now subst.
Qed.
Lemma existing_carry levels q :
  spare q<=3 -> spare (position (stay levels q))<=3.
Proof.
  revert q. induction levels as [|w ws IH]; intros q B;[exact B|].
  cbn [stay]. destruct (follow w q) as [p|] eqn:E;[|exact B].
  apply IH. destruct w as [|w].
  - rewrite (proj1 (quote_resets q E)). apply le_0_n.
  - cbn [follow] in E. eapply item_carry;[|exact E].
    eapply trans;[exact B|]. clear. induction w;cbn;auto using le_S,le_n.
Qed.
Lemma extension_carry fuel q :
  spare q<=3 -> spare (snd (descend fuel q))<=3.
Proof.
  revert q. induction fuel as [|n IH]; intros q B;[exact B|].
  cbn [descend]. destruct (child q) as [[k p]|] eqn:E;[|exact B].
  assert (Z:spare p=0).
  { unfold child in E. destruct (quote q) as [r|] eqn:Q.
    - injection E as A C. subst p. exact (proj1 (quote_resets q Q)).
    - destruct (listLength _) eqn:L;[discriminate|].
      injection E as A C. now subst p. }
  specialize (IH p). rewrite Z in IH. destruct (descend n p). apply IH,le_0_n.
Qed.
Theorem carry_bounded ctx s : spare (body (scan ctx s)) <= 3.
Proof.
  unfold scan. pose proof (existing_carry (parents ctx) (pos s 0 0) (le_0_n 3)) as B.
  destruct (if complete _ then _ else _) as [m|];[exact B|].
  unfold freshScope. remember (position _) as q.
  pose proof (extension_carry (length (pendingText q)) q B) as H.
  destruct (descend _ _) as [added z]. destruct (token z);exact H.
Qed.

(* The physical line recognizer is applied after matching every ancestor.
   A mismatching prefix consumes no character of that rejected ancestor. *)
Lemma complete_path ws q :
  complete (stay ws q)=true -> kept (stay ws q)=ws.
Proof.
  revert q. induction ws as [|w ws IH];intro q;[reflexivity|].
  cbn [stay]. destruct (follow w q) as [p|] eqn:E;[|discriminate].
  cbn [complete kept]. intro H. now rewrite (IH _ H).
Qed.
Theorem failed_parent ws q w rest : follow w q=None ->
  stay (w::ws) q=descended [] q false /\
  stay (w::rest) q=descended [] q false.
Proof. intros H. cbn [stay]. now rewrite H. Qed.
Theorem release_scope levels marker indent s :
  complete (stay levels (pos s 0 0))=false ->
  scan (context levels marker indent) s=scan (context levels None indent) s.
Proof. unfold scan. cbn [parents active openingIndent]. intro H. now rewrite H. Qed.

Definition genuineCloser m p :=
  andb (negb (deep (pendingText p) (spare p)))
       (closesLine boundary m (rowText (pendingText p))).
Theorem held_inside levels m indent s :
  let d:=stay levels (pos s 0 0) in
  complete d=true ->
  scan (context levels (Some m) indent) s =
  if genuineCloser m (position d) then
    view Close (position d) (context levels None indent)
  else view Payload (position d) (context levels (Some m) indent).
Proof.
  intros d C. unfold scan. cbn [parents active openingIndent].
  pose proof (complete_path levels _ C) as K. fold d in K |- *. rewrite C,K.
  unfold insideScope,token,genuineCloser,closesLine. rewrite physical_read.
  destruct (deep _ _);[reflexivity|].
  destruct (boundary _) as [t|];[|reflexivity]. cbn [consume].
  rewrite close_exact. now destruct (EditRender.closes m t).
Qed.
Theorem overhang_protects levels m indent s :
  let d:=stay levels (pos s 0 0) in
  let p:=position d in
  complete d=true -> 4<=spare p+countSpaces 4 (pendingText p) ->
  scan (context levels (Some m) indent) s=
  view Payload p (context levels (Some m) indent).
Proof.
  intros d p C D. rewrite (held_inside levels m indent s C).
  unfold genuineCloser,deep. fold d p. rewrite (proj1 (le_bool _ _) D). reflexivity.
Qed.
Print Assumptions held_inside.
Print Assumptions overhang_protects.

Lemma spaces_smaller n s : countSpaces n s <= countSpaces (S n) s.
Proof.
  revert s. induction n;intros [|x xs];try apply le_0_n.
  cbn [countSpaces]. destruct (Nat.eqb x 32);auto using le_n,le_n_S.
Qed.
Lemma spaces_in_row n s : countSpaces n s <= length s.
Proof.
  revert s. induction n;intros [|x xs];try apply le_0_n.
  cbn [countSpaces length]. destruct (Nat.eqb x 32);auto using le_0_n,le_n_S.
Qed.
Lemma no_deep_open levels d q :
  openingIndent (next (freshScope levels d q))<=3 \/ kind (freshScope levels d q)=Prose.
Proof.
  unfold freshScope. destruct (descend _ _) as [add x]. unfold token.
  destruct (deep _ _) eqn:H;[now right|].
  destruct (readFence _);[left|now right].
  cbn [next openingIndent]. apply le_bool. unfold deep in H.
  apply (leb_chain _ (spare x + countSpaces 4 (pendingText x))).
  - apply le_bool,plus_both;auto using le_n,spaces_smaller.
  - revert H. generalize (spare x+countSpaces 4 (pendingText x)).
    intros [|[|[|[|k]]]];cbn;congruence.
Qed.
Theorem opening_bounded ctx s :
  openingIndent ctx<=3 -> openingIndent (next (scan ctx s))<=3.
Proof.
  intro H. unfold scan.
  destruct (if complete _ then _ else _) as [m|];[exact H|].
  destruct (no_deep_open (kept (stay (parents ctx) (pos s 0 0))) (openingIndent ctx)
    (position (stay (parents ctx) (pos s 0 0)))) as [K|K];[exact K|].
  unfold freshScope in *. destruct (descend _ _) as [added p] in *.
  destruct (token p);[discriminate|exact H].
Qed.
Lemma drop_indent a b n : a < b+S n -> S (a-b) <= S n.
Proof.
  revert a. induction b as [|b IH];intros [|a] L;try exact L.
  - apply le_n_S,le_0_n.
  - apply IH. exact (le_S_n _ _ L).
Qed.
Lemma shift_limit indent carry n : indent<=3 -> carry<=3 ->
  Nat.leb 4 (carry+n)=true -> S (indent-carry)<=n.
Proof.
  intros A B D. destruct n.
  - rewrite <-plus_n_O in D. apply le_bool in D.
    pose proof (trans D B) as C. apply le_S_n,le_S_n,le_S_n in C. inversion C.
  - apply drop_indent. apply le_bool in D. exact (trans (le_n_S _ _ A) D).
Qed.
(* transform protects one actual space, never a marker or a neighbouring
   character. The chosen offset is relative to the unconsumed suffix. *)
Theorem parser_protection ctx s :
  let o:=scan ctx s in let p:=body o in
  openingIndent ctx<=3 -> deep (pendingText p) (spare p)=true ->
  openingIndent ctx - spare p < countSpaces 4 (pendingText p) /\
  prefixLength s o + (openingIndent ctx-spare p) < length s.
Proof.
  intros o p I D. pose proof (carry_bounded ctx s) as B. fold o p in B.
  pose proof (@shift_limit _ _ _ I B D) as K.
  split;[exact K|].
  assert (L: S (openingIndent ctx - spare p)<=length (pendingText p)) by
      (eapply trans;[exact K|apply spaces_in_row]).
  destruct (payload_suffix ctx s) as [a F]. fold o p in F.
  unfold prefixLength. fold p. rewrite F,length_app,sub_tail.
  unfold lt. rewrite plus_n_Sm. apply plus_both;auto using le_n.
Qed.
Print Assumptions parser_protection.

(* An implicit continuation is a distinct paragraph only on its first
   inline event. This applies equally to a span-first link/emphasis and a
   text-first line. Neither empty items nor embedded table/code events
   create a second host. *)
Theorem tight_admission pending closed noList table html code :
  needsParagraph pending closed noList table html code=true <->
  pending=true \/ (closed=true /\ noList=false /\ table=false /\ html=false /\ code=false).
Proof.
  destruct pending,closed,noList,table,html,code;cbn;intuition discriminate.
Qed.
Fixpoint implicitParagraphs events pending closed noList table html code :=
  match events with
  | 0=>0
  | S n=>if needsParagraph pending closed noList table html code
    then S (implicitParagraphs n false false noList table html code)
    else implicitParagraphs n pending closed noList table html code
  end.
Theorem tight_single n pending closed noList table html code :
  implicitParagraphs (S n) pending closed noList table html code =
  if needsParagraph pending closed noList table html code then 1 else 0.
Proof.
  revert pending closed. induction n;intros p c;unfold implicitParagraphs at 1;fold implicitParagraphs.
  - now destruct (needsParagraph _ _ _ _ _ _).
  - destruct (needsParagraph p c noList table html code) eqn:H.
    + change (S (implicitParagraphs (S n) false false noList table html code)=1). now rewrite IHn.
    + specialize (IHn p c). cbn [implicitParagraphs] in IHn. now rewrite H in IHn.
Qed.
Theorem continuation_after_block n :
  implicitParagraphs (S n) false true false false false false=1 /\
  implicitParagraphs (S n) false true false true false false=0 /\
  implicitParagraphs (S n) false true false false false true=0.
Proof. now rewrite !tight_single. Qed.
Print Assumptions continuation_after_block.

(* A row in this projection retains its real prefix, including tabs
   consumed by ancestors. Widths and positions are never serialized. *)
Definition BoundRow := (Text * Observation)%type.
Definition bind ctx s : BoundRow :=
  let o:=scan ctx s in (firstn (prefixLength s o) s,o).
Definition rawLine (r:BoundRow) := fst r ++ pendingText (body (snd r)).
Fixpoint prepare ctx (lines:list Text) : list BoundRow :=
  match lines with
  | []=>[]
  | s::rest=>let r:=bind ctx s in r::prepare (next (snd r)) rest
  end.
Fixpoint outgoing ctx (lines:list Text) : Context :=
  match lines with
  | []=>ctx
  | s::rest=>outgoing (next (scan ctx s)) rest
  end.
Theorem preserves_all_levels ctx lines :
  map rawLine (prepare ctx lines)=lines.
Proof.
  revert ctx. induction lines as [|s rest IH];intro ctx;[reflexivity|].
  cbn [prepare map]. rewrite IH. f_equal. exact (proj2 (source_partition ctx s)).
Qed.
Lemma compose_read ctx lines tail :
  prepare ctx (lines++tail)=prepare ctx lines++prepare (outgoing ctx lines) tail.
Proof.
  revert ctx. induction lines as [|s rest IH];intro ctx;[reflexivity|].
  cbn [app prepare outgoing]. now rewrite IH.
Qed.
Definition serialize frame :=
  match map rawLine frame with
  | []=>[]
  | s::rest=>flatten (rows s rest)
  end.
Theorem replay_source h commands cuts :
  let s:=now (replay h commands) in
  let view:=prepare beginScope (physical s) in
  readFile (pieces cuts (serialize view))=s /\
  prepare beginScope (physical (readFile (pieces cuts (serialize view))))=view.
Proof.
  intros s view. rewrite read_pieces.
  assert (I:serialize view=s).
  { unfold serialize,view. rewrite preserves_all_levels.
    pose proof (every_unit_covered s) as H. unfold physical. destruct (split s). exact H. }
  now rewrite I.
Qed.

(* Dependency closure for a splice. An old suffix is reusable when the
   entire ordered level stack, marker and indentation agree. No assumed
   synchronizing row is needed; in particular an unmatched opener can
   change every later projected role. *)
Definition sameContext (a b:Context) : {a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Fixpoint joinSuffix current old (xs:list Text) :=
  match xs with
  | []=>[]
  | x::tail=>if sameContext current old then prepare old xs
    else bind current x::joinSuffix (next (scan current x)) (next (scan old x)) tail
  end.
Theorem same_as_fresh current old xs :
  joinSuffix current old xs=prepare current xs.
Proof.
  revert current old. induction xs as [|x xs IH];intros c o;[reflexivity|].
  cbn [joinSuffix]. destruct (sameContext c o) as [E|N].
  - now subst.
  - now rewrite IH.
Qed.
Theorem localized_reparse ctx prefix deleted inserted tail :
  let a:=outgoing ctx prefix in
  prepare ctx prefix ++ prepare a inserted ++
  joinSuffix (outgoing a inserted) (outgoing a deleted) tail =
  prepare ctx (prefix++inserted++tail).
Proof.
  intro a. rewrite same_as_fresh,
    (compose_read ctx prefix (inserted++tail)),
    (compose_read (outgoing ctx prefix) inserted tail). reflexivity.
Qed.
Print Assumptions replay_source.
Print Assumptions localized_reparse.

Lemma measured_space s n i :
  i<countSpaces n s ->
  exists pre post:Text, s=pre++32::post /\ length pre=i.
Proof.
  revert s i. induction n as [|n IH];intros [|c xs] i L;cbn [countSpaces] in L;
    try solve [inversion L].
  destruct (Nat.eqb c 32) eqn:C;[|inversion L].
  apply eqb_true in C. subst c. destruct i as [|i].
  - exists [],xs. now split.
  - destruct (IH xs i (le_S_n _ _ L)) as [pre [post [E N]]].
    exists (32::pre),post. now rewrite E;cbn [length app];rewrite N.
Qed.
Theorem only_a_space ctx s :
  let o:=scan ctx s in let p:=body o in
  openingIndent ctx<=3 -> deep (pendingText p) (spare p)=true ->
  exists pre post:Text,
  s=pre++32::post /\ length pre=prefixLength s o+(openingIndent ctx-spare p).
Proof.
  intros o p I D.
  pose proof (proj1 (parser_protection ctx s I D)) as H. fold o p in H.
  destruct (measured_space _ _ H) as [l [r [E L]]].
  destruct (payload_suffix ctx s) as [a F]. fold o p in F.
  exists (a++l),r. split.
  - rewrite F,E. apply app_assoc.
  - unfold prefixLength. fold p. now rewrite F,!length_app,sub_tail,L.
Qed.
Print Assumptions only_a_space.
