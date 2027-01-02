(* Transport the actual first-block key through the whole group, then
   decode the table field or standalone fenced spelling independently. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering NativeEdit StringEditor Rank Balance
 Damage ScopeBoundaries SourceLex SourceMarkup CodeGroupProgram.
Require ReadingFrames StyledCodeField CodeCell SourceLayers BlockCodec FenceWriter.
Open Scope md_scope.
Set Implicit Arguments.

Lemma same_cell a b : sameCell a b=true -> a=b.
Proof.
 destruct a as [[i j]|],b as [[k l]|];try discriminate;[|reflexivity].
 cbn [sameCell]. intro E. apply andb_iff in E as [A B]. apply eqb_true in A,B. now subst.
Qed.
Lemma matching a b:matches a b=true -> exists k,identity a=Some k /\ identity b=Some k.
Proof.
 unfold matches. destruct (identity a) as [[i f l t]|],(identity b) as [[j g v u]|];try discriminate.
 intro E. apply andb_iff in E as [E C]. apply andb_iff in E as [E V].
 apply andb_iff in E as [I F]. cbn [serial fence language table] in *.
 apply eqb_true in I,F. apply ReadingFrames.text_identity in V. apply same_cell in C.
 subst. eauto.
Qed.
Fixpoint owns key_ xs:=match xs with
 | []=>True | h::t=>identity key_=identity h /\ identity h<>None /\ owns key_ t end.

Definition represent g:=match g with
 | []=>[] | h::_=>map (fun b=>(identity h,payload b)) g end.
