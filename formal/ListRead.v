(* Decode a list item from the wire. The independent container scanner
   owns indentation and delimiter priority. A Qt label is never a parser
   parameter. In particular the body may be empty. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering Native NativeEdit StringEditor Rank Balance Bridge
 Damage Selection Restriction ScopeBoundaries ContainerProgram ImageLabelProgram ImageLabel
 ImageNumber NumberedParagraph.
Require DecimalWrite SourceBlocks RetainedRows SemanticProgram ParagraphProgram RowIntervals
 DelimiterCompetition.
Record Item:=item { kindOf:nat; prefix:Text; indent:nat; box:nat; payload:Text }.
Definition label width s :=
 let m:=firstn width s in
 match m with
 | [_] =>(2,m++[32])
 | _=>let n:=readDigits (firstn (width-1) s) 0 in (1,m++gap n)
 end.
Definition task s :=
 match SourceBlocks.taskBox s with
 | Some (done,rest)=> (if done then 2 else 1,91::(if done then 120 else 32)::93::[32],rest)
 | None=>(0,[],s) end.
Definition parse s:option Item :=
 let tabs:=whitespace true s in
 let pad:=if Nat.eqb tabs 0 then countSpaces 3 s else tabs in
 let rest:=skipn pad s in
 match listLength rest with
 | 0=>None
 | S w=>
   let '(style,leader):=label (markLength rest) rest in
   let '(checked,tag,value):=task (skipn (S w) rest) in
   Some (item style (firstn pad s++leader++tag) pad checked value)
 end.
Definition read s:option Item :=
 match parents (next (ContainerProgram.scan beginScope s)) with
 | []=>None | _::_=>parse s end.
Lemma plain s:next (ContainerProgram.scan beginScope s)=beginScope ->read s=None.
Proof. intro E. unfold read. now rewrite E. Qed.
Definition plainStart s:=whitespace false s=0 /\ SourceBlocks.taskBox s=None.
Lemma digitStart x rest:digit x=true ->
 whitespace true (x::rest)=0 /\ countSpaces 3 (x::rest)=0 /\
 ContainerProgram.quote (pos (x::rest) 0 0)=None /\
 RetainedRows.plain (x::rest)=RetainedRows.plain rest.
Proof. do 58 (destruct x as [|x];[intro H;try discriminate;repeat split|]). discriminate. Qed.
Lemma parent s:listLength s>0 ->ContainerProgram.quote (pos s 0 0)=None ->
 countSpaces 3 s=0 ->read s=parse s.
Proof.
 intros W Q Spaces. destruct s as [|x t];[inversion W|].
 unfold read,ContainerProgram.scan. cbn [beginScope parents stay kept complete active position openingIndent].
 unfold freshScope. change (length (pendingText (pos (x::t) 0 0))) with (S (length t)).
 cbn [descend]. unfold child at 1. rewrite Q.
 change (pendingText (pos (x::t) 0 0)) with (x::t). rewrite Spaces.
 change (skipn 0 (x::t)) with (x::t).
 destruct (listLength (x::t));[inversion W|].
 destruct (descend _ _) as [xs p]. cbn [app]. destruct (token p);reflexivity.
Qed.
Lemma space_width ds n text :
 digits ds ->1<=length ds ->length ds<=9 ->whitespace false text=0 ->
 listLength (DecimalWrite.prefix ds n text)=S (length ds)+length (gap n).
Proof.
 intros D N B Z. destruct ds as [|x t];[inversion N|].
 set (s:=DecimalWrite.prefix (x::t) n text).
 destruct (DecimalWrite.list_read _ n text D N B) as [K _]. fold s in K.
 assert (X:whitespace true s=0) by exact (proj1 (digitStart x _ (proj1 D))).
 unfold listLength. rewrite X. change (skipn 0 s) with s. rewrite K.
 change (skipn (0+S (length (x::t))) s) with (skipn (S (length (x::t))) ((x::t)++46::gap n++text)).
 rewrite DelimiterCompetition.skip_next,drop_prefix.
 unfold gap. destruct (Nat.ltb n 10);cbn [skipn app whitespace horizontal Nat.eqb orb];now rewrite Z.
Qed.
Lemma parse_decimal ds n text :
 digits ds ->1<=length ds ->length ds<=9 ->readDigits ds 0=n ->plainStart text ->
 read (DecimalWrite.prefix ds n text)=Some (item 1 (DecimalWrite.prefix ds n []) 0 0 text).
Proof.
 intros D N B V [Z Task]. destruct ds as [|x t];[inversion N|].
 set (s:=DecimalWrite.prefix (x::t) n text).
 destruct (DecimalWrite.list_read _ n text D N B) as [K [W _]]. fold s in K,W.
 destruct (digitStart x (t++46::gap n++text) (proj1 D)) as [A [C [Q _]]].
 change (whitespace true s=0) in A. change (countSpaces 3 s=0) in C. rewrite parent by assumption.
 pose proof (space_width _ n _ D N B Z) as L. fold s in L.
 unfold parse. rewrite A,C. cbn [Nat.eqb]. change (skipn 0 s) with s. rewrite L,K.
 assert (U:s=((x::t)++[46])++gap n++text).
 { unfold s,DecimalWrite.prefix. now rewrite <-app_assoc. }
 assert (G:length ((x::t)++[46])=S (length (x::t))).
 { rewrite length_app,comm. reflexivity. }
 assert (R:skipn (S (length (x::t))+length (gap n)) s=text).
 { rewrite U,<-G,<-length_app,app_assoc. apply RowIntervals.keep_rows. }
 assert (P:label (S (length (x::t))) s=(1,((x::t)++[46])++gap n)).
 { unfold label. rewrite U,<-G,keep_prefix,G.
   replace (S (length (x::t))-1) with (length (x::t)) by (destruct t;reflexivity).
   assert (P:firstn (length (x::t)) (((x::t)++[46])++gap n++text)=x::t)
      by (rewrite <-app_assoc;apply keep_prefix).
   rewrite P,V. destruct t;reflexivity. }
 rewrite P. cbn [Nat.add] in R|-*. rewrite R. unfold task. rewrite Task. cbn [firstn app].
 unfold DecimalWrite.prefix. rewrite <-!app_assoc. reflexivity.
Qed.
Theorem numbered n text :n<limit 9 ->plainStart text ->
 exists leader,SemanticProgram.marker [] [] n=Some leader /\
 read (leader++text)=Some (item 1 leader 0 0 text).
Proof.
 intros B S. destruct (DecimalWrite.written _ B) as [ds [P [D [N [K V]]]]].
 exists (DecimalWrite.prefix ds n []). split.
 - unfold SemanticProgram.marker. rewrite P. unfold DecimalWrite.prefix. now rewrite append_nil.
 - replace (DecimalWrite.prefix ds n []++text) with (DecimalWrite.prefix ds n text)
    by (unfold DecimalWrite.prefix;rewrite append_nil,<-app_assoc;reflexivity).
   now apply parse_decimal.
Qed.
Print Assumptions numbered.
