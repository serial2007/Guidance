(* A source object's ordinal is a separate rank from its UTF-16 start
   and from its Qt position. Neither total text length nor a second,
   possibly different column-count function can choose this occurrence. *)
From Corelib Require Import Lists.ListDef.
Require Import SourceLex ImageLabelProgram EditRender Operations Rendering NativeEdit StringEditor
 SourceMarkup LocationLoop DelimiterLocation DelimiterCuts DelimiterTrace
 NotificationPairing OccurrenceClosure RecoveryPath RecoveryTotal.
Set Implicit Arguments.

(* Only outer inline objects. Link labels are separate scopes. Image
   attributes must already have been decoded by the object reader. *)
Open Scope md_scope.
Definition picturePlacement attrs :=
 placement (ImageLabelProgram.number (getName "width" attrs)) (ImageLabelProgram.number (getName "height" attrs))
           (getName "original" attrs) (getName "rotation" attrs).
Definition identityOf t :=
 match instruction t with
 | Equation display tex=>Some (key true tex [] [] display noPlacement)
 | Picture target label attrs=>Some (key false target label
     (getName "title" attrs) false (picturePlacement attrs))
 | _=>None
 end.
Fixpoint entries ts pos :=
 match ts with
 | []=>[]
 | t::tail=>
   let rest:=entries tail (pos+length (slice t)) in
   match identityOf t with
   | None=>rest
   | Some id=>sourceSlot pos (Some id) true::rest end
 end.
Definition ordinal pre := length (entries pre 0).
Lemma split_entries pre post : forall pos,
 entries (pre++post) pos=entries pre pos++entries post (pos+rawSize pre).
Proof.
 induction pre as [|t pre IH];intro pos.
 - unfold rawSize. cbn [flat_map length]. now rewrite zero.
 - cbn [app entries]. rewrite IH,raw_cons,assoc. now destruct (identityOf t).
Qed.
Lemma nth_append {A} (pre:list A) x post :
 RecoveryTotal.nth (pre++x::post) (length pre)=Some x.
Proof. induction pre;[reflexivity|exact IHpre]. Qed.

Theorem object_at pre t post id :
 identityOf t=Some id ->
 RecoveryTotal.nth (entries (pre++t::post) 0) (ordinal pre)=
 Some (sourceSlot (rawSize pre) (Some id) true).
Proof.
 intro K. unfold ordinal. rewrite split_entries. cbn [entries Nat.add]. rewrite K. apply nth_append.
Qed.

(* There is exactly one possible anchor at this ordinal. The incoming
   observation can suppress it, but cannot substitute its neighbour. *)
Theorem object_at_iff ts pre t post id observed a :
 ts=pre++t::post -> identityOf t=Some id ->
 (RecoveryTotal.nth (project (entries ts 0) observed) (ordinal pre)=Some (Some a) <->
 length (entries ts 0)=length observed /\
 RecoveryTotal.nth observed (ordinal pre)=Some (Some id) /\ a=rawSize pre).
Proof.
 intros -> K. split.
 - intro H. apply original_ordinal in H as [L [x [X [Y [_ A]]]]].
   rewrite (@object_at pre t post id K) in X. injection X as X. subst x. auto.
 - intros [L [N A]]. apply original_ordinal. split;[exact L|].
   exists (sourceSlot (rawSize pre) (Some id) true).
   split;[now apply object_at|]. auto.
Qed.

(* The raw occurrence identified by the projected anchor supplies the
   whole old slice and its inverse, even if the payload recurs elsewhere. *)
Theorem bound_occurrence refs raw pre t post id observed a :
 let ts:=tokens refs raw in
 ts=pre++t::post -> identityOf t=Some id ->
 RecoveryTotal.nth (project (entries ts 0) observed) (ordinal pre)=Some (Some a) ->
 RecoveryTotal.nth observed (ordinal pre)=Some (Some id) /\
 complete (lookup a (index (fun _=>true) 0 ts))
          raw (flat_map slice pre) (slice t) (flat_map slice post).
Proof.
 intros ts E I H. apply (@object_at_iff ts pre t post id observed a E I) in H as [_ [N ->]].
 split;[exact N|]. exact (@index_correct refs raw (fun _=>true) pre t post [] E eq_refl).
Qed.

Theorem equal_ordinal_unique ts p x q u y v id id2 :
 ts=p++x::q -> ts=u++y::v ->
 identityOf x=Some id -> identityOf y=Some id2 ->
 ordinal p=ordinal u -> rawSize p=rawSize u /\ id=id2.
Proof.
 intros E F X Y O.
 pose proof (@object_at p x q id X) as A. pose proof (@object_at u y v id2 Y) as B.
 rewrite <-E,O,F,B in A. now injection A.
Qed.
Print Assumptions object_at_iff.
Print Assumptions bound_occurrence.
Print Assumptions equal_ordinal_unique.
