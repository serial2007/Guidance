(* Once the metadata scanner has decided which gaps to replace, their
   offsets and values are untrusted. Run the builder, independently trim
   the piece updates, and commit only the paired result. A failed scan or
   a failed append leaves the pre-repair candidate in place. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Native NativeEdit Rendering
 Selection Reload Gap Middle SourceCall SourceCallProgram WriteState WriteExec
 WriteCommit WriteStage.

Definition GapInput := (nat*nat*Text)%type.
Definition fieldsOf (args:list GapInput) : list FrozenChange :=
 map (fun '(a,n,v)=>(Some a,Some n,v)) args.
Fixpoint slices old cursor (args:list GapInput) :=
 match args with
 | []=>Tail (skipn cursor old)
 | (a,n,v)::rest=>Change (selected old cursor (a-cursor)) (selected old a n) v
                         (slices old (a+n) rest)
 end.

Lemma gap_stream old args : forall cursor prefix result,
 spellChanges old (fieldsOf args) (Some (cursor,prefix))=Some result ->
 let p:=slices old cursor args in
 before p=skipn cursor old /\ result=prefix++after p /\ NativeEdit.legal old cursor p.
Proof.
 induction args as [|[[a n] v] rest IH];intros cursor prefix result.
 - cbn [fieldsOf map spellChanges nativeCommit slices before after NativeEdit.legal].
   intro H. injection H as H. auto.
 - cbn [fieldsOf map spellChanges]. unfold nativeReplace.
   destruct (permits cursor (length old) a n) eqn:A,
     (seam old a) eqn:L,(seam old (a+n)) eqn:R;try discriminate.
   cbn [negb]. intro H. destruct (IH _ _ _ H) as [X [Y Z]].
   destruct (grant_inside _ _ _ _ A) as [C [P N]].
   pose proof (split_order _ _ C) as Q.
   assert (K:length (selected old cursor (a-cursor))=a-cursor).
   { apply selected_size. now rewrite Q. }
   pose proof (selected_size old a n (add_within _ _ _ P N)) as B.
   cbn [slices before after NativeEdit.legal]. rewrite K,B,Q,X.
   split.
   + rewrite <-concat_skipn. pose proof (concat_skipn old cursor (a-cursor)) as E.
     now rewrite Q in E.
   + split;[unfold selected;now rewrite Y,<-!app_assoc|auto].
Qed.

Definition OwnerActions := Text -> Built -> option (list GapInput).
Definition reconcile (actions:OwnerActions) : Reconcile := fun old b=>
 match actions old b with
 | None=>b
 | Some args=>
   match spellChanges (output b) (fieldsOf args) (Some (0,[])) with
   | None=>b
   | Some v=>built v (execute (narrow [] (storage (slices (output b) 0 args))) (tree b)) (changes b)
   end
 end.
Theorem owner_agreement actions : preservesTree (reconcile actions).
Proof.
 intros old b E. unfold reconcile. destruct (actions old b) as [args|];[|exact E].
 destruct (spellChanges _ _ _) as [v|] eqn:H;[|exact E].
 destruct (gap_stream _ _ _ _ _ H) as [B [V L]].
 change (before (slices (output b) 0 args)=output b) in B.
 set (p:=slices (output b) 0 args) in *.
 unfold agrees in *. cbn [tree output]. rewrite E,<-B,V.
 apply (proj2 (one_source_for_both p (eq_ind_r (fun s=>NativeEdit.legal s 0 p) L B))).
Qed.

Theorem projected_commit cap limit actions r ticket d mapped n gs raw hints diff t b rich :
 soundRoot d ->
 doStageMapped cap (touch ticket d) mapped n gs raw hints diff t=Some b ->
 let tx:=sealed ticket d b in
 exactStage t b /\ doCommit limit (reconcile actions) r tx rich=
                  commitSpec limit (reconcile actions) r tx rich.
Proof.
 intros D H. exact (stage_commit cap limit _ r ticket d mapped n gs raw hints diff t b rich
                   D (owner_agreement actions) H).
Qed.
Print Assumptions gap_stream.
Print Assumptions owner_agreement.
Print Assumptions projected_commit.
