(* The public run is read from the committed history glyph. A face
   dictionary cannot supply another image label, link spelling or TeX.
   A source preview bypasses the formatter before this projection. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank
 Balance Selection Restriction Damage ScopeBoundaries FragmentState SemanticProgram
 AuthoredFormat CapturedRows ClipboardCopyProgram.
Require PublicKernel PublicProgram PublicSelection ClipboardCopy SemanticProjection
 AuthorityTrace OwnerVersions HistoryPublication ObservedSession RootCoherence.

Definition part k b pos g :=
 let a:=actual g (inkOf k g) in
 PublicSelection.run [character g] pos (image a) (nativeFormula (image a) (math a))
   (orb (code (roleOf k b)) (fixedPitch a)) (display a) (tex a)
   (imageName a) (alt a) (imageTitle a) (bold a) (italic a) (strike a).
Definition classify k b g :=
 let r:=part k b 0 g in
 PublicKernel.classify (PublicSelection.image r) (PublicSelection.math r) (PublicSelection.mono r).
Theorem typed_object k b g :
 classify k b g=
 match objectData g with
 | Equation _ _ _=>PublicKernel.TeX
 | Picture _ _ _ _=>PublicKernel.Picture
 | _=>if orb (code (roleOf k b)) (fixedPitch (inkOf k g))
      then PublicKernel.Code else PublicKernel.Text end.
Proof. unfold classify,part,actual. now destruct (objectData g). Qed.

Definition expose k b g :=
 (character g,payload g,fixedRole (code (roleOf k b)) (actual g (inkOf k g))).
Definition packetRow k b:=(roleOf k b,map (expose k b) (letters b)).
Lemma cons_equal {A:Type} (x y:A) u v:x::u=y::v ->x=y /\ u=v.
Proof. intro E. injection E. auto. Qed.
Lemma same_role k h mode b z :
 typed k mode b=typed h mode z ->packetRow k b=packetRow h z.
Proof.
 unfold typed,contents,columns,characters,packetRow. intro T.
 injection T as C A P F. rewrite A. f_equal.
 unfold expose. rewrite A in F|-*. revert C P F.
 generalize (code (roleOf h z)). generalize (letters b). generalize (letters z).
 intros r l v. revert r. induction l as [|x l IH];intros [|y r] C P F;try discriminate;try reflexivity.
 injection C as C E. injection P as P G. apply cons_equal in F as [F K].
 cbn [map]. rewrite C,P,(fixed_required _ _ _ _ F). f_equal. now apply IH.
Qed.
Lemma all_rows k h mode bs zs :
 map (typed k mode) bs=map (typed h mode) zs ->
 map (packetRow k) bs=map (packetRow h) zs.
Proof.
 revert zs. induction bs as [|x t IH];intros [|y u] E;try discriminate;try reflexivity.
 apply cons_equal in E as [L R]. cbn [map]. rewrite (same_role _ _ _ _ _ L). now rewrite (IH u R).
Qed.
Theorem feed p read survey n s :
 AuthorityTrace.consistent p read survey n s ->
 let live:=ObservedSession.dictionary (survey n) in
 let mode:=ObservedSession.mode (survey n) in
 let opened:=read mode (OwnerVersions.raw (HistoryPublication.doc s)) in
 let before:=map (packetRow live) (HistoryPublication.blocks s) in
 let after:=map (packetRow (AuthorityTrace.attributes opened)) (AuthorityTrace.rows opened) in
 before=after /\
 (forall first count,firstn count (skipn first before)=firstn count (skipn first after)).
Proof.
 intros [T _] live mode opened before after.
 assert (E:before=after) by exact (all_rows _ _ _ _ _ T).
 now rewrite E.
Qed.
Theorem exact_formula k b g pos a z text display meta :
 objectData g=Equation text display meta ->
 let r:=part k b pos g in let out:=PublicSelection.issued a z r in
 PublicProgram.tex out=true /\ PublicProgram.picture out=true /\
 PublicProgram.data out=text /\ PublicProgram.display out=display /\
 PublicProgram.instances out=length (copied a z pos [character g]).
Proof. intro E. unfold part,actual. rewrite E,ClipboardCopy.one_range. repeat split. Qed.
Theorem exact_picture k b g pos a z url alt title meta :
 objectData g=Picture url alt title meta ->
 let out:=PublicSelection.issued a z (part k b pos g) in
 PublicProgram.tex out=false /\ PublicProgram.picture out=true /\
 PublicProgram.path out=url /\ PublicProgram.description out=alt /\ PublicProgram.caption out=title /\
 PublicProgram.instances out=length (copied a z pos [character g]).
Proof. intro E. unfold part,actual. rewrite E,ClipboardCopy.one_range. repeat split. Qed.
Print Assumptions feed.
Print Assumptions exact_formula.
Print Assumptions exact_picture.
