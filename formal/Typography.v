(* The extracted predicates consume logical fields. Font engines are
   not axioms: a measured box is an observation indexed by a concrete
   request, and no claim about rasterized pixels follows. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Native NativeEdit Rendering StringEditor
 Rank Balance Selection Restriction Damage ScopeBoundaries TypographyProgram.
Require ScriptFaceProgram ScriptFace AuthoredFormat CapturedRows
 SemanticProgram SemanticProjection RefHistory Bridge ParagraphWire PageSplice.

Definition preferred local global:=match local with []=>global|_=>local end : Text.
Theorem code_resolved current fixed local global :
 codeFormat current fixed local global=([preferred local global],true).
Proof.
 unfold codeFormat,preferred,chosen. destruct (queueEqual _ _) as [->|N];destruct fixed;reflexivity.
Qed.

Module S:=ScriptFaceProgram.
Definition mono local english kind other (fonts:S.Queue) auto :=
 S.charFormat (S.styleSource local english kind false true other) (Some fonts) auto.

(* For text-only rows the result is the least upper bound of all
   measurements. A formula/image forces intrinsic layout anywhere. *)
Fixpoint upper h (xs:list nat) :=match xs with []=>True|x::t=>x<=h /\ upper h t end.

(* Bind the independent point-size column and the inline code bit at
   every corresponding captured UTF-16 position. Text is the exact
   logical scalar token (empty means absent), not a rendered pixel size. *)
Module A:=AuthoredFormat.
Module C:=CapturedRows.
Module M:=SemanticProgram.
Module F:=FragmentState.
Record Environment:=environment {
 codeFamily:Text; defaultSize:Text; zoom:Text; device:Text
}.
Inductive Queue:=Fixed (names:list Text) | BodyQueue.
Record Request:=request {
 kind:Queue; logicalSize:Text; fromParent:bool; factor:Text; target:Text
}.
Definition resolve settings prior fixed size :=
 let automatic:=match size with []=>true|_=>false end in
 request (if fixed:bool then Fixed (fst (codeFormat prior true [] (codeFamily settings))) else BodyQueue)
     (if inherited automatic (negb automatic) then defaultSize settings else size)
     automatic (zoom settings) (device settings).
Definition specification settings fixed size :=
 request (if fixed:bool then Fixed [codeFamily settings] else BodyQueue)
    (match size with []=>defaultSize settings|_=>size end)
    (match size with []=>true|_=>false end) (zoom settings) (device settings).
Theorem canonical settings prior fixed size :
 resolve settings prior fixed size=specification settings fixed size.
Proof. unfold resolve. rewrite code_resolved. destruct size;reflexivity. Qed.
Definition faceAt k g:=C.actual g (C.inkOf k g).
Definition inputs k b g:=
 (C.fixedRole (M.code (C.roleOf k b)) (faceAt k g),A.pointSize (faceAt k g)).
Definition agreement k h xs ys:=
 forall i j b d x y,
 F.readBlock xs i=Some b ->F.readBlock ys i=Some d ->
 C.readGlyph j (F.letters b)=Some x ->C.readGlyph j (F.letters d)=Some y ->
 A.image (faceAt k x)=false ->
 inputs k b x=inputs h d y /\
 forall fixed,C.fixedRole (M.code (C.roleOf k b)) (faceAt k x)=Some fixed ->
 forall settings current previous,
 let spec:=specification settings fixed (A.pointSize (faceAt k x)) in
 resolve settings current fixed (A.pointSize (faceAt k x))=spec /\
 resolve settings previous fixed (A.pointSize (faceAt h y))=spec.
Theorem same_inputs k h xs ys pure p:
 A.sameAttributes pure (C.capture k pure p xs) (C.capture h pure p ys) ->
 agreement k h xs ys.
Proof.
 intros E i j b d x y B D X Y I.
 pose proof (C.read_row k pure p xs i) as L. rewrite B in L.
 pose proof (C.read_row h pure p ys i) as R. rewrite D in R.
 destruct (E i _ _ _ _ _ _ _ _ L R) as [_ [Q W]].
 specialize (W j). rewrite Q in W. change j with (0+j) in W.
 rewrite !C.glyph_key in W. change (0+j) with j in W. rewrite X,Y in W.
 cbn [option_map] in W. pose proof (f_equal (fun a:option (list (option Text))=>match a with Some fs=>fs|None=>[] end) W) as H. cbn beta iota in H.
 pose proof (proj2 (A.text_size _ _ _ _ I H)) as Z.
 unfold faceAt in Z. unfold inputs,faceAt. rewrite Q,(C.fixed_required _ _ _ _ H),Z. split;[reflexivity|].
 intros fixed _ settings current previous. split;apply canonical.
Qed.
