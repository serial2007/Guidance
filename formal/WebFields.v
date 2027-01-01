(* Only the name of a table span, an entire style attribute or the
   interior of an actual style value can be changed. A failed range
   check returns the unmodified tag, including every earlier field. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Rank Balance Bridge Operations Restriction Damage
 SourceLex ScopeBoundaries WebKernel WebProgram.
Require HtmlKernel HtmlOwnership NativeEdit.
Open Scope md_scope.

Lemma name_same a b : same a b=true -> a=b.
Proof.
 revert b. induction a as [|c t IH];intros [|d r];try discriminate;[reflexivity|].
 cbn [same]. destruct (Nat.eqb _ _) eqn:E;[|discriminate].
 apply eqb_true in E. intro T. now rewrite E,(IH _ T).
Qed.
Lemma whole_value q inside after :
 any (Nat.eqb q) inside=false ->
 dropWhile (until q) (inside++q::after)=q::after.
Proof.
 induction inside as [|c t IH].
 - unfold until. cbn [app dropWhile]. rewrite NativeEdit.self_equal. reflexivity.
 - cbn [any app dropWhile]. unfold until. destruct (Nat.eqb q c) eqn:E;[discriminate|].
   destruct (Nat.eqb c q) eqn:R;[apply eqb_true in R;subst;rewrite NativeEdit.self_equal in E;discriminate|exact IH].
Qed.

Definition validField (tag:Text) base a :=
 base<=first a /\ first a<beginValue a /\ beginValue a<=pastValue a /\
 pastValue a<=stop a /\ stop a<=length tag.
Lemma in_scope tag base a :
 andb (Nat.leb base (first a))
   (content (first a) (beginValue a) (pastValue a) (stop a) (length tag))=true ->
 validField tag base a.
Proof.
 unfold content,Nat.ltb. intro H.
 repeat match goal with E:andb _ _=true|-_=>apply andb_iff in E as [? ?] end.
 unfold validField. repeat split;now apply le_bool.
Qed.
Inductive Change tag cells strip scaling cell (scale:Text->Text) a : nat->nat->Text->Prop :=
 | Span : cells=true -> cell=true ->
    (lowerText (key a)=rawASCII "colspan" \/ lowerText (key a)=rawASCII "rowspan") ->
    Change tag cells strip scaling cell scale a (first a) (S (first a)) [120]
 | Remove : strip=true -> lowerText (key a)=rawASCII "style" ->
    Change tag cells strip scaling cell scale a (first a) (stop a) []
 | Resize : scaling=true -> lowerText (key a)=rawASCII "style" ->
    Change tag cells strip scaling cell scale a (beginValue a) (pastValue a)
       (scale (selected tag (beginValue a) (pastValue a-beginValue a))).
Lemma chosen tag cells strip scaling cell scale a lo hi value :
 cut scale tag a (action cells strip scaling cell a)=Some (lo,hi,value) ->
 Change tag cells strip scaling cell scale a lo hi value.
Proof.
 unfold action,choose. destruct (andb (andb cells cell) _) eqn:C.
 - intro E;injection E as E H V;subst. apply andb_iff in C as [C K].
   apply andb_iff in C as [A B]. apply Span;try assumption.
   destruct (same _ "colspan") eqn:S;[left|right];apply name_same;assumption.
 - destruct (andb strip _) eqn:E.
   + intro H. injection H as L R V. subst. apply andb_iff in E as [U N].
     apply Remove;[exact U|now apply name_same].
   + destruct (andb scaling _) eqn:S;[|discriminate].
     intro H. injection H as L R V. subst. apply andb_iff in S as [U N].
     apply Resize;[exact U|now apply name_same].
Qed.
Lemma ordered tag cells strip scaling cell scale a lo hi v base :
 validField tag base a -> Change tag cells strip scaling cell scale a lo hi v ->
 base<=lo /\ lo<=hi /\ hi<=length tag.
Proof.
 intros [A [B [C [D E]]]] K. inversion K;subst.
 - split;[exact A|]. split;[apply le_S,le_n|]. exact (trans B (trans C (trans D E))).
 - split;[exact A|]. split;[|exact E]. exact (trans (le_S_n _ _ (le_S _ _ B)) (trans C D)).
 - split;[exact (trans A (le_S_n _ _ (le_S _ _ B)))|]. split;[exact C|exact (trans D E)].
Qed.
Inductive Authorized tag cells strip scaling cell scale : nat->list Attribute->Text->Prop :=
 | Unchanged p attrs : Authorized tag cells strip scaling cell scale p attrs (skipn p tag)
 | Keep p a t rest :
   Authorized tag cells strip scaling cell scale p t rest ->
   Authorized tag cells strip scaling cell scale p (a::t) rest
 | Use p a t lo hi value rest :
   validField tag p a -> Change tag cells strip scaling cell scale a lo hi value ->
   p<=lo -> lo<=hi -> hi<=length tag ->
   Authorized tag cells strip scaling cell scale hi t rest ->
   Authorized tag cells strip scaling cell scale p (a::t)
      (selected tag p (lo-p)++value++rest).
Theorem only_granted tag cells strip scaling cell scale attrs : forall p answer,
 rewrite tag cells strip scaling cell scale p attrs=Some answer ->
 Authorized tag cells strip scaling cell scale p attrs answer.
Proof.
 induction attrs as [|a t IH];intros p answer H.
 - injection H as <-. constructor.
 - cbn [rewrite] in H. destruct (cut _ _ _ _) as [[[lo hi] value]|] eqn:E;[|apply Keep;now apply IH].
   destruct (andb _ _) eqn:G;[|discriminate].
   destruct (rewrite _ _ _ _ _ _ _ _) as [rest|] eqn:T;[|discriminate].
   injection H as <-. apply in_scope in G. apply chosen in E.
   destruct (@ordered tag cells strip scaling cell scale a lo hi value p G E) as [L [A B]]. eapply Use;eauto.
Qed.
Theorem render_grant tag start cells strip scaling cell scale :
 Authorized tag cells strip scaling cell scale 0
   (fields (length tag) (length tag) (skipn start tag))
   (render tag start cells strip scaling cell scale).
Proof.
 unfold render. destruct (rewrite _ _ _ _ _ _ _ _) eqn:H;[eapply only_granted;exact H|constructor].
Qed.
Theorem outside_cells tag start scale :
 render tag start true false false false scale=tag.
Proof.
 unfold render. generalize (fields (length tag) (length tag) (skipn start tag)).
 intro attrs. induction attrs;[reflexivity|]. exact IHattrs.
Qed.
Print Assumptions whole_value.
Print Assumptions render_grant.
Print Assumptions outside_cells.

(* Even a value containing whole tags or text looking like a second
   attribute is consumed by one transition, including its closing quote. *)
Lemma named_word word :
 SourceLex.any (fun c=>negb (name c)) word=false ->
 dropWhile name (word++61::[])=61::[] /\
 forall tail,dropWhile name (word++61::tail)=61::tail.
Proof.
 induction word as [|x w IH];intro H;[now split|].
 cbn [any] in H. destruct (name x) eqn:N;[|discriminate].
 destruct (IH H) as [A B]. cbn [app dropWhile]. rewrite N. auto.
Qed.
Lemma quoted_field size fuel x w value tail :
 white x=false -> name x=true -> Nat.eqb x 62=false ->
 any (fun c=>negb (name c)) (x::w)=false ->
 any (Nat.eqb 34) value=false ->
 let label:=x::w in
 let raw:=label++61::34::value++34::tail in
 fields (S fuel) size raw=
 attr (size-length raw) (size-length (value++34::tail)) (size-length (34::tail))
    (size-length tail) label::fields fuel size tail.
Proof.
 intros W A G N V label raw.
 assert (L:leftTrim raw=raw).
 { unfold leftTrim,raw,label. cbn [app dropWhile]. now rewrite W. }
 assert (P:dropWhile name raw=61::34::value++34::tail).
 { exact (proj2 (named_word _ N) _). }
 assert (K:prefixWhile name raw=label).
 { unfold prefixWhile. rewrite P. unfold raw. now rewrite length_app,cancel_end,keep_prefix. }
 cbn [fields]. rewrite L,P,K. unfold raw at 1. unfold label at 1.
 cbn [app]. rewrite G,A.
 cbn [negb]. change (leftTrim (61::34::value++34::tail)) with (61::34::value++34::tail).
 cbn iota beta. change (leftTrim (34::value++34::tail)) with (34::value++34::tail).
 cbn iota beta. change (quoted 34) with true. cbn iota beta.
 rewrite (whole_value 34 value tail V). reflexivity.
Qed.
Print Assumptions quoted_field.
