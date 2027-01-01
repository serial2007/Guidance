(* Relate the scanner's (start,past) pairs to the exact positions used
   by the pending-field loop. The offset is relative to the opening '['.
   The lexical item includes whitespace and escapes in its original form. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Selection Restriction Damage Reload ScopeBoundaries Fields Lineage LegacyProgram
 FooterTransfer FieldPositions FieldIntervals.

Fixpoint atRank (xs:list (nat*nat)) i :=
 match xs,i with [],_=>None|h::_,0=>Some h|_::t,S n=>atRank t n end.
Lemma start_pair values:forall i prefix,
 i<length values ->
 let a:=prefix+offset values i in
 atRank (indexed (S prefix) values) i=Some (a,a+length (lookup values i)).
Proof.
 induction values as [|x xs IH];intros [|i] prefix L;try solve [inversion L].
 - cbn [offset lookup indexed atRank]. now rewrite <-plus_n_Sm,<-plus_n_O.
 - cbn [indexed atRank offset lookup]. rewrite (IH i (S prefix+length x) (le_S_n _ _ L)).
   rewrite !assoc,<-plus_n_Sm,<-plus_n_O. reflexivity.
Qed.
Lemma field_split values:forall i,i<length values ->
 exists pre post,
 encode values=pre++lookup values i++post /\
 offset values i=S (length pre) /\
 (pre=[] \/ exists t,pre=t++[44]) /\
 (post=[] \/ exists t,post=44::t).
Proof.
 induction values as [|x xs IH];intros [|i] L;try solve [inversion L].
 - exists [],(flat_map (fun v=>44::v) xs). repeat split;auto.
   destruct xs;[now left|right;now eexists].
 - destruct (IH i (le_S_n _ _ L)) as [a [z [E [A [Before After]]]]].
   exists (x++44::a),z.
   assert (K:encode (x::xs)=x++44::encode xs).
   { destruct xs;[inversion L;inversion H0|reflexivity]. }
   rewrite K,E. cbn [lookup offset]. rewrite A,length_app. cbn [length]. rewrite <-!plus_n_Sm,<-!plus_n_O.
   split;[now rewrite <-app_assoc|]. split;[reflexivity|]. split;[|exact After].
   right. destruct Before as [->|[b ->]].
   + exists x. reflexivity.
   + exists (x++44::b). now rewrite <-app_assoc.
Qed.
Theorem recovered_field count arr size raw intervals i :
 fields count arr size raw=Some intervals ->i<count ->
 let values:=rawFields raw in
 let field_:=lookup values i in let a:=offset values i in
 atRank intervals i=Some (a,a+length field_) /\
 selected (91::raw++[93]) a (length field_)=field_ /\
 (exists pre post,raw=pre++field_++post /\ a=S (length pre) /\
        (pre=[] \/ exists t,pre=t++[44]) /\
        (post=[] \/ exists t,post=44::t)).
Proof.
 intros S L values f a.
 destruct (accepted _ _ _ _ _ S) as [_ [_ [_ [_ [_ [K [B C]]]]]]].
 rewrite <-C in L. destruct (field_split _ _ L) as [pre [post [E T]]].
 rewrite K in E. fold values in E,T,B,L. fold a in T. fold f in E.
 split;[rewrite B;exact (start_pair values i 0 L)|].
 split;[|exists pre,post;auto]. rewrite E,(proj1 T),<-!app_assoc.
 exact (copy_exact (91::pre) f (post++[93])).
Qed.
Print Assumptions recovered_field.
