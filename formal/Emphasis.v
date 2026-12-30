(* No Qt values or parser callbacks. Read an emitted emphasis pair from
   the physical units on both sides of the backtick run, independently
   of the length selected by codeSpan and of every payload unit. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor FenceLexer EmphasisProgram
  ScopeProgram ScopeNative Scopes FieldProgram MathProgram MathScope TableInput
  TableFrameProgram TableFrame.
Set Implicit Arguments.

(* The first non-star after the optional delete pair must be a tick. *)
Definition readStars d (s:Text) :=
  match s with
  | 96::_=>Some (marks false false d)
  | 42::96::_=>Some (marks false true d)
  | 42::42::96::_=>Some (marks true false d)
  | 42::42::42::96::_=>Some (marks true true d)
  | _=>None end.
Definition readMarks (s:Text) :=
  match s with 126::126::r=>readStars true r | _=>readStars false s end.
Fixpoint backwards (s:Text) :=
  match s with []=>[] | x::xs=>backwards xs++[x] end.
Lemma flip l r : backwards (l++r)=backwards r++backwards l.
Proof.
  induction l;[cbn;induction (backwards r);cbn;congruence|].
  cbn [backwards app]. now rewrite IHl,app_assoc.
Qed.
Lemma mirror n x : backwards (copies n x)=copies n x.
Proof.
  induction n;[reflexivity|]. cbn [backwards copies]. rewrite IHn.
  clear. induction n;cbn;congruence.
Qed.
Lemma otherSide m extra body :
  backwards (inlineCode m extra body)=inlineCode m extra (backwards body).
Proof.
  unfold inlineCode,wrap,codeSpan,stars.
  rewrite !flip,!mirror. assert (D:backwards (deletion m)=deletion m) by
    (destruct m as [b i []];reflexivity).
  now rewrite D,!app_assoc.
Qed.
Theorem no_merge a b : bits a=bits b -> a=b.
Proof. destruct a as [[] [] []],b as [[] [] []];cbn;congruence. Qed.
Lemma read_start m extra body :
  readMarks (inlineCode m extra body)=Some m.
Proof. destruct m as [[] [] []];reflexivity. Qed.
Definition inspect (field:Text) :=
  (readMarks field,readMarks (backwards field)).
Theorem read_both m extra body :
  inspect (inlineCode m extra body)=(Some m,Some m).
Proof. unfold inspect. now rewrite otherSide,!read_start. Qed.

(* The physical field writer may retain an arbitrary prefix and suffix,
   e.g. a pre-existing bold fragment and its empty HTML boundary.
   Select only the code fragment, without searching for its spelling. *)
Definition fromField (text:Text) left right :=
  firstn (length text-(left+right)) (skipn left text).
Lemma read_inside l x r :
  fromField (l++x++r) (length l) (length r)=x.
Proof.
  unfold fromField. rewrite !length_app,drop_prefix.
  rewrite (commute (length x)).
  rewrite assoc,sub_plus. apply keep_prefix.
Qed.

(* Compose the actual computed table position, the owned source
   replacement and a fresh grid lookup. Surrounding fields may contain
   duplicates, unpaired markup and any UTF-16 units. *)
Theorem table_code_roundtrip prefix earlier left old right tail
         pre post m width body whole rich trailing :
  let run:=inlineCode m width body in
  let text:=pre++run++post in
  let next:=splice old 0 (length old) text in
  let c:=locate left old right whole rich trailing in
  let d:=locate left next right whole rich trailing in
  let p:=rowWire prefix in
  let r:=rowWire earlier in
  let input:=p++r++rowString (left++old::right)++tail in
  let result:=p++r++rowString (left++text::right)++tail in
  exists a z, c=Some a /\ d=Some z /\
    tableWrite input (skipRows 0 prefix) (length r+first a) (stop a-first a) (encode text)=result /\
    tableWrite result (skipRows 0 prefix) (length r+first z) (stop z-first z) (encode old)=input /\
    inspect (fromField (reopenField (encode text)) (length pre) (length post))=(Some m,Some m).
Proof.
  intros run text next c d p r input result.
  assert (E:next=text).
  { unfold next,splice. cbn [firstn app Nat.add].
    assert (Z:skipn (length old) old=[]) by (clear;induction old;[reflexivity|assumption]).
    rewrite Z. clear. induction text;cbn;congruence. }
  unfold d,next. pose proof (parsed_edit prefix earlier left old right tail
        0 (length old) text whole rich whole rich trailing) as H.
  cbn zeta in H. unfold next in E. rewrite E in H|-*.
  destruct H as [a [z [A [B [W [U L]]]]]].
  exists a,z. repeat split;try assumption.
  rewrite L. unfold text. rewrite read_inside. apply read_both.
Qed.
Print Assumptions no_merge.
Print Assumptions read_both.
Print Assumptions table_code_roundtrip.
(* The ordinary rich writer emits the inline code directly. It does NOT
   pass its marked text through the repair encoder. Track the unmodified
   run at its absolute position even if its own payload contains pipes,
   unmatched markers, a second occurrence, or several code runs. *)
Definition rawRow left field right :=
  124::(packFields (map encode left)++field++124::packFields (map encode right)).
Theorem direct_field prefix earlier left old right tail pre post m width body
          whole rich trailing :
  let before:=rowWire prefix in let rows:=rowWire earlier in
  let run:=inlineCode m width body in
  let field:=pre++run++post in
  let input:=before++rows++rowString (left++old::right)++tail in
  let wire:=before++rows++rawRow left field right++tail in
  exists a,
  locate left old right whole rich trailing=Some a /\
  let pos:=skipRows 0 prefix+length rows+first a in
  tableWrite input (skipRows 0 prefix) (length rows+first a) (stop a-first a) field=wire /\
  selected wire (pos+length pre) (length run)=run /\
  inspect (selected wire (pos+length pre) (length run))=(Some m,Some m).
Proof.
  intros before rows run field input wire.
  pose proof (cursor_from_wire left old right whole rich trailing) as [rest H].
  unfold locate. rewrite H. eexists. split;[reflexivity|].
  cbn [first stop]. rewrite sub_plus,skip_exact.
  change (0+length (rowWire prefix)) with (length before).
  set (leading:=124::packFields (map encode left)).
  set (trailingPart:=124::packFields (map encode right)).
  set (start:=before++rows++leading).
  assert (B:input=start++encode old++trailingPart++tail).
  { unfold input,rowString,start,leading,trailingPart. rewrite marked_append,pack_append.
    cbn [map packFields].
    rewrite <- !app_assoc. cbn [app]. now rewrite <- !app_assoc. }
  assert (C:wire=start++field++trailingPart++tail).
  { unfold wire,rawRow,start,leading,trailingPart. rewrite <- !app_assoc. cbn [app].
    now rewrite <- !app_assoc. }
  assert (P:length before+(length rows+fieldStart left)=length start)
    by (unfold start; now rewrite !length_app).
  split.
  - unfold tableWrite. now rewrite P,B,C,write_exact.
  - assert (R:selected wire (length before+length rows+fieldStart left+length pre)
               (length run)=run).
    { rewrite <- (assoc (length before) (length rows)),P,C,<-length_app.
      unfold field. rewrite <- !app_assoc. rewrite (app_assoc start pre).
      apply copy_exact. }
    rewrite R. split; [reflexivity|unfold run; apply read_both].
Qed.
Print Assumptions direct_field.
(* Relate the actual bitwise C++ operations to the normalized bit sum.
   heading controls whether inherited heading weight is authored bold.
   No assumption on the input style, string, selection or zoom. *)
Definition nativeMask m := Nat.lor (Nat.lor (if bold m then 1 else 0)
                                               (if italic m then 2 else 0))
                                  (if strike m then 4 else 0).
Definition testFlag word flag := negb (Nat.eqb (Nat.land word flag) 0).
Definition wrapArgs word := marks (testFlag word 1) (testFlag word 2) (testFlag word 4).
Lemma native_flags m : nativeMask m=bits m /\ wrapArgs (nativeMask m)=m.
Proof. destruct m as [[] [] []];split;reflexivity. Qed.
Theorem cannot_swallow first last :
  nativeMask first=nativeMask last -> first=last.
Proof.
  intro E. pose proof (proj2 (native_flags first)) as F.
  rewrite E,(proj2 (native_flags last)) in F. now symmetry.
Qed.
Theorem direct_code_in_table prefix earlier left old right tail pre post
        heading heavy slanted deleted width body whole rich trailing :
  let m:=applied heading heavy slanted deleted in
  let run:=inlineCode (wrapArgs (nativeMask m)) width body in
  let field:=pre++run++post in
  let p:=rowWire prefix in let r:=rowWire earlier in
  let src:=p++r++rowString (left++old::right)++tail in
  exists a, locate left old right whole rich trailing=Some a /\
    let wire:=tableWrite src (skipRows 0 prefix) (length r+first a)
                (stop a-first a) field in
    wire=p++r++rawRow left field right++tail /\
    inspect (selected wire (skipRows 0 prefix+length r+first a+length pre)
                  (length run))=(Some m,Some m).
Proof.
  intros m run field p r src.
  destruct (direct_field prefix earlier left old right tail pre post m width body whole rich trailing)
    as [a [A [W [_ H]]]].
  exists a. split;[assumption|].
  unfold src,p,r,field,run. rewrite (proj2 (native_flags m)),W. auto.
Qed.
Print Assumptions cannot_swallow.
Print Assumptions direct_code_in_table.
(* For the native (non-repair) path derive both new endpoints from
   the physical separator grammar. Here Interior says that there is no
   additional unquoted column separator. The ambiguous-pipe recovery
   path is a separate theorem in MathScope, not a parser axiom. *)
Lemma join_interior l r : Interior l -> Interior r -> Interior (l++r).
Proof.
  intros L R. induction L;cbn [app];[assumption|now apply UnitField|now apply QuoteField].
Qed.
Lemma ticks_safe n : Interior (copies n 96).
Proof.
  induction n;[apply NilField|]. cbn [copies]. apply UnitField;try discriminate;assumption.
Qed.
Lemma marks_safe m n s : Interior s -> Interior (inlineCode m n s).
Proof.
  intro S. unfold inlineCode,wrap,codeSpan.
  assert (D:Interior (deletion m)) by
    (destruct m as [a b []];cbn [deletion strike];repeat constructor;discriminate).
  assert (A:Interior (stars m)) by
    (unfold stars; generalize ((if bold m then 2 else 0)+(if italic m then 1 else 0));
     intro k; induction k;[constructor|apply UnitField;try discriminate;assumption]).
  repeat apply join_interior;auto using ticks_safe.
Qed.
Lemma all_encoded xs : enclosed (map encode xs).
Proof. induction xs;[exact I|]. split;[apply quote_safe|assumption]. Qed.
Lemma insert_safe l f r :
  Interior f -> enclosed (map encode l++f::map encode r).
Proof.
  intro F. induction l;[split;[assumption|apply all_encoded]|].
  split;[apply quote_safe|assumption].
Qed.
Theorem reread_native_column left pre post right m width body whole rich trailing :
  let run:=inlineCode m width body in
  let field:=encode pre++run++encode post in
  let wire:=rawRow left field right in
  let parsed:=gridChoice (length (map encode left++field::map encode right))
     (rawFields 0 1 1 (skipn 1 wire)) whole rich trailing in
  Interior body ->
  exists a rest, skipn (length (map encode left)) parsed=a::rest /\
    first a=fieldStart left /\
    let cell:=selected wire (first a) (stop a-first a) in
    cell=field /\ inspect (fromField cell (length (encode pre)) (length (encode post)))=(Some m,Some m).
Proof.
  intros run field wire parsed H.
  assert (T:Interior field).
  { apply join_interior;[apply quote_safe|]. apply join_interior;[apply marks_safe;assumption|apply quote_safe]. }
  set (xs:=map encode left++field::map encode right).
  assert (W:wire=124::packFields xs) by (unfold wire,rawRow,xs;rewrite pack_append;reflexivity).
  assert (G:parsed=layoutFields 0 1 xs).
  { unfold parsed. rewrite W. change
      (gridChoice (length xs) (rawFields 0 1 1 (packFields xs)) whole rich trailing=layoutFields 0 1 xs).
    assert (V:enclosed xs) by (apply insert_safe;assumption).
    assert (N:xs<>[]) by (unfold xs;destruct left;discriminate).
    destruct xs;[contradiction|]. now apply required_edges. }
  rewrite G. unfold xs. rewrite rank_offset.
  eexists; eexists. split;[reflexivity|]. split;[reflexivity|].
  cbn [first stop]. rewrite sub_plus.
  change (selected ((124::packFields (map encode left))++field++124::packFields (map encode right))
                    (length (124::packFields (map encode left))) (length field)=field /\
    inspect (fromField (selected ((124::packFields (map encode left))++field++124::packFields (map encode right))
      (length (124::packFields (map encode left))) (length field))
      (length (encode pre)) (length (encode post)))=(Some m,Some m)).
  rewrite copy_exact. unfold field. rewrite read_inside. split;[reflexivity|apply read_both].
Qed.
Print Assumptions reread_native_column.
