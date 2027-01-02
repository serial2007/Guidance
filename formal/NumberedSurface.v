(* Connect the bound decimal writer to the whole-file owner reader and
   the projected header. A blank paragraph needs no glyph witness. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering Native NativeEdit StringEditor Rank Balance Bridge
 Damage Selection Restriction ScopeBoundaries ContainerProgram ImageLabelProgram ImageLabel
 ImageNumber NumberedParagraph OwnerSurface.
Require ListRead OwnerSequence RawSource RetainedRows DecimalWrite SemanticProgram
 RowIntervals InputIntent IntentTape PasteIntent SourceLayers StyledPayload.

Definition ordinary text :=
 ListRead.plainStart text /\ RetainedRows.plain text=true /\
 forall col, child (pos text col 0)=None /\ token (pos text col 0)=None.
Lemma empty :ordinary [].
Proof. repeat split. Qed.

Lemma prose_tail fuel s col :
 (forall k,child (pos s k 0)=None /\ token (pos s k 0)=None) ->
 let '(path,q):=descend fuel (pos s col 0) in token q=None.
Proof.
 intros F. destruct (F col) as [A B]. destruct fuel;[exact B|].
 cbn [descend]. now rewrite A.
Qed.
Lemma decimal_line ds n text:
 digits ds ->1<=length ds ->length ds<=9 ->ordinary text ->
 let wire:=DecimalWrite.prefix ds n text in
 kind (ContainerProgram.scan beginScope wire)=Prose /\
 RetainedRows.plain wire=true.
Proof.
 intros D N B [[Z _] [P F]] wire. destruct ds as [|x t];[inversion N|].
 destruct (ListRead.digitStart x (t++46::gap n++text) (proj1 D)) as [_ [C [Q _]]].
 change (countSpaces 3 wire=0) in C. change (quote (pos wire 0 0)=None) in Q.
 pose proof (ListRead.space_width _ n _ D N B Z) as L. fold wire in L.
 split.
 - unfold ContainerProgram.scan. cbn [beginScope parents stay kept complete active position openingIndent].
   unfold freshScope. change (length (pendingText (pos wire 0 0))) with (S (length (t++46::gap n++text))).
   cbn [descend]. unfold child at 1. rewrite Q.
   change (pendingText (pos wire 0 0)) with wire. rewrite C. change (skipn 0 wire) with wire.
   rewrite L. cbn [Nat.add].
   assert (R:skipn (S (length (x::t)+length (gap n))) wire=text).
   { assert (U:wire=((x::t)++[46])++gap n++text)
       by (unfold wire,DecimalWrite.prefix;now rewrite <-app_assoc).
     assert (G:length ((x::t)++[46])=S (length (x::t))) by (rewrite length_app,comm;reflexivity).
     change (skipn (S (length (x::t))+length (gap n)) wire=text).
     rewrite U,<-G,<-length_app,app_assoc. apply RowIntervals.keep_rows. }
   rewrite R. set (col:=contentColumn _ _ _).
   match goal with |-context [descend ?k (pos text ?col_ 0)] =>
     pose proof (prose_tail k text col_ F) as E;
     destruct (descend k (pos text col_ 0)) as [path q] end.
   now rewrite E.
 - unfold wire,DecimalWrite.prefix. clear wire L Q C B N. revert D.
   generalize (x::t). intro ds. induction ds as [|h tail IH];intro D.
   + unfold gap. destruct (Nat.ltb n 10);exact P.
   + cbn [app]. rewrite (proj2 (proj2 (proj2 (ListRead.digitStart h _ (proj1 D))))). exact (IH (proj2 D)).
Qed.
Definition itemValue refs leader text :=
 OwnerSequence.readItem refs false (ListRead.item 1 leader 0 0 text).
Theorem written_role refs n text :n<limit 9 ->ordinary text ->
 exists leader wire,
 SemanticProgram.marker [] [] n=Some leader /\
 SemanticProgram.item 0 [] [] [] n [] [] text=Some wire /\
 wire=leader++text /\
 OwnerSequence.decode refs wire=OwnerSequence.Done [itemValue refs leader text] /\
 forall p mode t,PasteIntent.headers (IntentTape.tape (PasteIntent.material p mode t
    [itemValue refs leader text]))=[listRole 1 leader 0 0 false].
Proof.
 intros B S. destruct (DecimalWrite.written _ B) as [ds [Num [D [N [K V]]]]].
 destruct (decimal_line ds n text D N K S) as [C P].
 pose proof (ListRead.parse_decimal ds n text D N K V (proj1 S)) as R.
 exists (DecimalWrite.prefix ds n []),(DecimalWrite.prefix ds n text).
 assert (M:SemanticProgram.marker [] [] n=Some (DecimalWrite.prefix ds n [])).
 { unfold SemanticProgram.marker,DecimalWrite.prefix. now rewrite Num,append_nil. }
 assert (W:DecimalWrite.prefix ds n text=DecimalWrite.prefix ds n []++text)
   by (unfold DecimalWrite.prefix;rewrite append_nil,<-app_assoc;reflexivity).
 split;[exact M|]. split;[unfold SemanticProgram.item;rewrite M,W;reflexivity|].
 split;[exact W|]. split.
 - unfold OwnerSequence.decode. rewrite RetainedRows.just_one by exact P.
   cbn [RawSource.referenceRows]. rewrite C.
   destruct (DecimalWrite.prefix ds n text) as [|h tail];[discriminate R|].
   cbn [OwnerSequence.decodeRows OwnerSequence.reduce OwnerSequence.resume OwnerSequence.seal EditRender.role original].
   now rewrite R.
 - intros p mode t. rewrite PasteIntent.material_roles. reflexivity.
Qed.
Print Assumptions written_role.

(* A numbered operation places the marker on the actual header. This
   conclusion is about the very tape used by the next version. *)
Require Kernel SemanticProjection.
Lemma keep {A:Type} (xs:list A) i :
 Nat.leb i (length xs)=true ->length (firstn i xs)=i.
Proof.
 revert i. induction xs as [|x t IH];intros [|n] H;try reflexivity;try discriminate.
 cbn [firstn length]. f_equal. now apply IH.
Qed.
Definition required i n next :=
 exists leader header rest,SemanticProgram.marker [] [] n=Some leader /\
   skipn i (IntentTape.tape next)=IntentTape.Start header::rest /\
   SemanticProgram.listing header=Some (1,leader) /\
   (n<limit 9 ->forall refs text,ordinary text ->
     OwnerSequence.decode refs (leader++text)=OwnerSequence.Done [itemValue refs leader text]).
Theorem at_position i n old next :
 InputIntent.issue old (InputIntent.Number i n)=Some next ->
 required i n next.
Proof.
 unfold InputIntent.issue. destruct (SemanticProgram.marker [] [] n) as [leader|] eqn:M;[|discriminate].
 unfold InputIntent.changeList. destruct (skipn i (IntentTape.tape old)) as [|[r|] tail] eqn:H;try discriminate.
 unfold IntentTape.applyOp,IntentTape.applyRange. rewrite H.
 destruct (Kernel.permits _ _ _ _) eqn:P;[|discriminate].
 injection 1 as <-. unfold Kernel.permits in P.
 apply andb_iff in P as [[_ B]%andb_iff _].
 exists leader,(InputIntent.listed r (Some (1,leader))).
 cbn [IntentTape.tape firstn map IntentTape.classify].
 pose proof (@keep _ _ _ B) as K.
 match goal with |-context [skipn i (?left++?right)]=>
   pose proof (proj2 (RowIntervals.keep_rows left right)) as R end.
 rewrite K in R. rewrite R. eexists. split;[exact M|]. split;[reflexivity|].
 split;[destruct r;reflexivity|].
 intros N refs text T. destruct (written_role refs n text N T) as [mark_ [wire [A [_ [W [Q _]]]]]].
 rewrite M in A. injection A as <-. now rewrite <-W.
Qed.
Print Assumptions at_position.
