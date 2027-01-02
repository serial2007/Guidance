(* The extracted predicates consume logical fields. Font engines are
   not axioms: a measured box is an observation indexed by a concrete
   request, and no claim about rasterized pixels follows. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Native NativeEdit Rendering StringEditor
 Rank Balance Selection Restriction Damage ScopeBoundaries TypographyProgram.
Require ScriptFaceProgram ScriptFace AuthoredFormat CapturedRows
 SemanticProgram SemanticProjection RefHistory Bridge ParagraphWire PageSplice.

Theorem priority image formula block fixed:
 face image formula block fixed=
 match image,formula,block,fixed with
 | true,true,_,_=>Formula |true,false,_,_=>Picture
 | false,_,true,_ |false,_,_,true=>Code |_,_,_,_=>Prose end.
Proof. destruct image,formula,block,fixed;reflexivity. Qed.
Theorem authored_role automatic formula fixed image fitted eqSize baseSize logical :
 authored automatic formula fixed image fitted eqSize baseSize logical=
 if automatic:bool then [] else if formula:bool then eqSize else
 match image,fixed,fitted with false,true,true=>baseSize|_,_,_=>logical end.
Proof. destruct automatic,formula,image,fixed,fitted;reflexivity. Qed.
Definition preferred local global:=match local with []=>global|_=>local end : Text.
Theorem code_resolved current fixed local global :
 codeFormat current fixed local global=([preferred local global],true).
Proof.
 unfold codeFormat,preferred,chosen. destruct (queueEqual _ _) as [->|N];destruct fixed;reflexivity.
Qed.
Theorem ascii_fixed unchanged needsHint fitted styled ascii :
 reuseAscii (andb (negb needsHint) unchanged) fitted styled ascii=true <->
 unchanged=true /\ needsHint=false /\ fitted=false /\ styled=false /\ ascii=true.
Proof. destruct unchanged,needsHint,fitted,styled,ascii;cbn;intuition discriminate. Qed.

Module S:=ScriptFaceProgram.
Definition mono local english kind other (fonts:S.Queue) auto :=
 S.charFormat (S.styleSource local english kind false true other) (Some fonts) auto.
Theorem measure_code d local english kind extra auto current fixed legacy global :
 let out:=codeFormat current fixed legacy global in
 measurement d (mono local english kind extra (fst out) auto)=[preferred legacy global].
Proof. rewrite code_resolved. reflexivity. Qed.
Theorem measure_script d f w name :
 S.fixedPitch (S.authored f)=false ->S.imageFormat (S.authored f)=false ->
 ScriptFace.member (S.valueOr [] (S.familyProperty (S.applyFace (S.forFormat d f) f w))) name ->
 ScriptFace.member (measurement d f) name.
Proof.
 intros F I. unfold measurement. rewrite I,F. apply ScriptFace.includes_drawn_family.
Qed.
Lemma earlier_min a b:earlier a b=Nat.min a b.
Proof.
 revert b. induction a as [|a IH];intros [|b];try reflexivity.
 unfold earlier. change (Nat.ltb (S a) (S b)) with (Nat.ltb a b).
 unfold earlier in IH. cbn [Nat.min]. rewrite <-(IH b). destruct (Nat.ltb a b);reflexivity.
Qed.
Lemma later_max a b:later a b=Nat.max a b.
Proof.
 revert b. induction a as [|a IH];intros [|b];try reflexivity.
 unfold later. change (Nat.ltb (S b) (S a)) with (Nat.ltb b a).
 unfold later in IH. cbn [Nat.max]. rewrite <-(IH b). destruct (Nat.ltb b a);reflexivity.
Qed.
Theorem covers_paste first last dirty :
 let '(a,z):=pasteRange first last dirty in
 a<=first /\ a<=last /\ first<z /\ last<z /\
 match dirty with None=>True|Some (i,j)=>a<=i /\ j<z end.
Proof.
 unfold pasteRange. destruct (ParagraphWire.maximum first last) as [L F].
 destruct dirty as [[i j]|].
 - rewrite earlier_min,later_max. destruct (ParagraphWire.maximum (S (Nat.max first last)) (S j)) as [J M].
   pose proof (RefHistory.minL (Nat.min first last) i) as A.
   split;[exact (trans A (RefHistory.minL _ _))|].
   split;[exact (trans A (RefHistory.minR _ _))|].
   split;[exact (trans (le_n_S _ _ F) M)|].
   split;[exact (trans (le_n_S _ _ L) M)|]. split;[apply RefHistory.minR|exact J].
 - split;[apply RefHistory.minL|]. split;[apply RefHistory.minR|].
   split;[now apply le_n_S|]. split;[now apply le_n_S|exact I].
Qed.

(* For text-only rows the result is the least upper bound of all
   measurements. A formula/image forces intrinsic layout anywhere. *)
Fixpoint upper h (xs:list nat) :=match xs with []=>True|x::t=>x<=h /\ upper h t end.
Lemma height_limit xs:forall h bound,
 measuredHeight (map (@Some nat) xs) h<=bound <->h<=bound /\ upper bound xs.
Proof.
 induction xs as [|x xs IH];intros h bound;[cbn;tauto|].
 cbn [map measuredHeight upper]. rewrite IH.
 destruct (ParagraphWire.maximum h x) as [X H].
 split;[intros [L T];exact (conj (trans H L) (conj (trans X L) T))|].
 intros [A [B T]]. split;[now apply max_up|assumption].
Qed.
Theorem tallest marker first rest :
 let height:=textHeight marker (map (@Some nat) (first::rest)) in
 upper height (first::rest) /\ forall other,upper other (first::rest)->height<=other.
Proof.
 set (xs:=first::rest). change (let height:=measuredHeight (map (@Some nat) xs) 0 in
  upper height xs /\ forall other,upper other xs->height<=other).
 intro h. split;[exact (proj2 (proj1 (height_limit xs 0 h) (le_n _)))|].
 intro k. unfold h. rewrite height_limit. intro K. auto using le_0_n.
Qed.
Lemma natural before after :forall h,measuredHeight (before++None::after) h=0.
Proof. induction before as [|[x|] rest IH];intro h;try reflexivity. apply IH. Qed.
Theorem object_height marker before after:textHeight marker (before++None::after)=0.
Proof. destruct before as [|[x|] rest];try reflexivity;cbn [textHeight app measuredHeight];apply natural. Qed.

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
Print Assumptions same_inputs.
Print Assumptions tallest.
Print Assumptions covers_paste.
Print Assumptions measure_code.
