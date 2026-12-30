(* Concrete physical rows and arbitrary, possibly repeated cell payloads.
   Establish the serialization seam from the row and column themselves. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender StringEditor Operations Rendering Rank Balance Bridge
  ScopeNative ScopeProgram Scopes FieldProgram MathProgram MathScope
  TableInput TableFrameProgram.
Set Implicit Arguments.

Theorem owner_required a b c d live same left right :
  issued a b c d live same left right=true ->
  a=c /\ b=d /\ (if live then same=true else left=true \/ right=true).
Proof.
  unfold issued,matchOwner.
  destruct (Nat.eqb a c) eqn:A,(Nat.eqb b d) eqn:B;try discriminate.
  apply eqb_true in A,B. subst.
  destruct live,same,left,right;cbn;intuition discriminate.
Qed.
Fixpoint rowWire (rows:list Text) : Text :=
  match rows with []=>[] | x::xs=>x++LF::rowWire xs end.
Lemma skip_exact xs : forall start,skipRows start xs=start+length (rowWire xs).
Proof.
  induction xs as [|x xs IH];intro start; [now rewrite <-plus_n_O|].
  cbn [rowWire skipRows]. rewrite IH,length_app. cbn [length].
  rewrite assoc. now rewrite <-plus_n_Sm.
Qed.
Theorem frame_edges prefix header divider body :
  let gridRows:=header::divider::body in
  let '(start,stop):=physicalRange prefix gridRows in
  start=length (rowWire prefix) /\ S stop=length (rowWire prefix++rowWire gridRows).
Proof.
  cbn zeta. unfold physicalRange. rewrite !skip_exact,length_app.
  cbn [Nat.add]. split;[reflexivity|].
  cbn [rowWire]. rewrite length_app. cbn [length].
  rewrite <-!plus_n_Sm. generalize (length (rowWire prefix)+(length header+length (divider++LF::rowWire body))). intros [|n];reflexivity.
Qed.
Lemma pack_append xs ys :
  packFields (xs++ys)=packFields xs++packFields ys.
Proof.
  induction xs;[reflexivity|]. cbn [packFields app]. rewrite IHxs,<-app_assoc. reflexivity.
Qed.
Lemma marked_append (xs ys:list Text) :
  map encode (xs++ys)=map encode xs++map encode ys.
Proof. induction xs;cbn;[reflexivity|]. now rewrite IHxs. Qed.
Definition rowString fields := 124::packFields (map encode fields).
Definition fieldStart left := S (length (packFields (map encode left))).

(* No validity premise on any of the surrounding sections, the field
   that was edited, or the inserted text. Parameter i need not be a
   valid caret: splice is total and its output remains a single field. *)
Theorem located_edit prefix earlier left original right tail i removed value :
  let next:=splice original i removed value in
  let leading:=rowWire prefix in
  let leadRows:=rowWire earlier in
  let offset:=length leadRows+fieldStart left in
  let old:=leading++leadRows++rowString (left++original::right)++tail in
  let written:=tableWrite old (skipRows 0 prefix) offset (length (encode original)) (encode next) in
  written=leading++leadRows++rowString (left++next::right)++tail /\
  reopenField (encode next)=next /\
  (forall whole rich trailing,
   let updated:=map encode (left++next::right) in
   gridChoice (length updated) (rawFields 0 1 1 (packFields updated)) whole rich trailing=
     layoutFields 0 1 updated).
Proof.
  intros next leading leadRows offset old written.
  split.
  - unfold written,tableWrite,old,offset,fieldStart,rowString. rewrite skip_exact.
    change (0+length (rowWire prefix)) with (length leading).
    rewrite !marked_append, !pack_append.
    set (first:=124::packFields (map encode left)).
    change (splice (leading++leadRows++(first++(encode original++124::packFields (map encode right)))++tail)
                   (length leading+(length leadRows+length first)) (length (encode original))
                   (encode next) =
            leading++leadRows++(first++(encode next++124::packFields (map encode right)))++tail).
    rewrite <- !length_app.
    rewrite <- !(app_assoc first), <- !(app_assoc (encode original)), <- !(app_assoc (encode next)).
    rewrite !(app_assoc leadRows first), !(app_assoc leading (leadRows++first)). apply write_exact.
  - split;[apply literal_roundtrip|].
    intros. exact (proj1 (arbitrary_repair_arity 0 1 left next right whole rich trailing)).
Qed.
Print Assumptions frame_edges.
Print Assumptions located_edit.
(* Tie the offset used by located_edit to the output of reparsing
   the physical row. The computed field rank is independent of how often
   its contents or either of its neighbours occur in the document. *)
Lemma commute a b : a+b=b+a.
Proof.
  induction a;[cbn;now rewrite <-plus_n_O|].
  cbn. now rewrite IHa,<-plus_n_Sm.
Qed.
Lemma rank_offset before : forall start value tail,
  let a:=start+length (packFields before) in
  skipn (length before) (layoutFields 0 start (before++value::tail))=
    span a (a+length value) false::layoutFields 0 (S (a+length value)) tail.
Proof.
  induction before as [|h t IH];intros start v r.
  - cbn [length layoutFields skipn app packFields Nat.add].
    now rewrite <-plus_n_O,(commute (length v)).
  - cbn [length layoutFields skipn app packFields]. rewrite IH.
    rewrite length_app. cbn [length].
    rewrite assoc,(commute start (length h)),<-plus_n_Sm. reflexivity.
Qed.
Theorem cursor_from_wire left x right whole rich trailing :
  let fields:=map encode (left++x::right) in
  let parsed:=gridChoice (length fields)
     (rawFields 0 1 1 (skipn 1 (rowString (left++x::right)))) whole rich trailing in
  exists rest, skipn (length left) parsed=
    span (fieldStart left) (fieldStart left+length (encode x)) false ::rest.
Proof.
  intros fields parsed.
  pose proof (proj1 (arbitrary_repair_arity 0 1 left x right whole rich trailing)) as C.
  change (parsed=layoutFields 0 1 fields) in C.
  rewrite C. unfold fields. rewrite marked_append. cbn [map].
  assert (H:length (map encode left)=length left).
  { clear C. induction left;[reflexivity|]. cbn [map length]. now rewrite IHleft. }
  rewrite <-H,rank_offset. eexists. reflexivity.
Qed.
Print Assumptions cursor_from_wire.
(* Read the offset from the re-parsed input. Neither the coordinate
   nor the length is supplied by the caller. An arbitrary edit changes
   the field width, so also re-derive the new endpoint. *)
Definition locate left x right whole rich trailing :=
  let fields:=map encode (left++x::right) in
  let parsed:=gridChoice (length fields)
    (rawFields 0 1 1 (skipn 1 (rowString (left++x::right)))) whole rich trailing in
  match skipn (length left) parsed with []=>None | cut::_=>Some cut end.

Theorem parsed_edit prefix earlier left old right tail i count value
                    oldWhole oldRich newWhole newRich trailing :
  let oldField:=locate left old right oldWhole oldRich trailing in
  let next:=splice old i count value in
  let newField:=locate left next right newWhole newRich trailing in
  let start:=skipRows 0 prefix in
  let firstRow:=rowWire earlier in
  let input:=rowWire prefix++firstRow++rowString (left++old::right)++tail in
  let result:=rowWire prefix++firstRow++rowString (left++next::right)++tail in
  exists a z,
    oldField=Some a /\ newField=Some z /\
    tableWrite input start (length firstRow+first a) (stop a-first a) (encode next)=result /\
    tableWrite result start (length firstRow+first z) (stop z-first z) (encode old)=input /\
    reopenField (encode next)=next.
Proof.
  intros prior next fresh start firstRow input result.
  destruct (cursor_from_wire left old right oldWhole oldRich trailing) as [t A].
  destruct (cursor_from_wire left next right newWhole newRich trailing) as [r B].
  unfold prior,fresh,locate. rewrite A,B. eexists; eexists. split;[reflexivity|].
  split;[reflexivity|]. cbn [first stop]. rewrite !sub_plus.
  split;[exact (proj1 (located_edit prefix earlier left old right tail i count value))|].
  split;[|apply literal_roundtrip].
  pose proof (proj1 (located_edit prefix earlier left next right tail 0 (length next) old)) as D.
  assert (K:splice next 0 (length next) old=old).
  { unfold splice. cbn [firstn app Nat.add].
    assert (Z:skipn (length next) next=[]) by (clear;induction next;[reflexivity|assumption]).
    rewrite Z. clear. induction old;cbn;congruence. }
  now rewrite K in D.
Qed.
Print Assumptions parsed_edit.
