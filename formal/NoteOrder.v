(* A hidden write is attached to exactly one retained unit. Page
   boundaries, edits before that unit and empty subtrees must not
   change the ordering of its raw offsets. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Native Operations Rendering NativeEdit StringEditor
 Selection Restriction Rank Balance Damage NoteProgram.
Require QtSlices GapBinding GapProgress RecoveryBounds WriteState.

Lemma include_left s:includeNotes None s=s.
Proof. destruct s as [[a b]|];reflexivity. Qed.
Lemma associative a b c:
 includeNotes (includeNotes a b) c=includeNotes a (includeNotes b c).
Proof. destruct a as [[x y]|],b as [[i j]|],c as [[k l]|];reflexivity. Qed.
Lemma reduce s xs : collect s xs=includeNotes s (collect None xs).
Proof.
 revert s. induction xs as [|h t IH];intro s;[reflexivity|].
 cbn [collect]. rewrite IH,include_left,(IH h),associative. reflexivity.
Qed.
Lemma concatenate a xs ys:
 collect a (xs++ys)=collect (collect a xs) ys.
Proof. revert a. induction xs;intro a0;[reflexivity|apply IHxs]. Qed.
Lemma leaf_join xs ys :
 leaf (xs++ys)=includeNotes (leaf xs) (leaf ys).
Proof.
 unfold leaf. rewrite QtSlices.mapped_join,concatenate. apply reduce.
Qed.
Theorem branch_correct pages:
 branch pages=leaf (flat_map (fun page=>page) pages).
Proof.
 induction pages as [|h t IH];[reflexivity|].
 cbn [flat_map]. rewrite leaf_join,<-IH. unfold branch. cbn [map collect].
 rewrite include_left. apply reduce.
Qed.

(* A hierarchy can be regrouped at every level. The flattening
   witness is the note stream, not a caller-provided pair of edges. *)
Inductive Summarizes:list Note->Summary->Prop:=
 | empty:Summarizes [] None
 | one x:Summarizes [x] (single x)
 | join xs a ys b:Summarizes xs a -> Summarizes ys b ->
    Summarizes (xs++ys) (includeNotes a b).
Theorem all_levels xs value:Summarizes xs value ->value=leaf xs.
Proof.
 intro H. induction H;try reflexivity. now rewrite leaf_join,IHSummarizes1,IHSummarizes2.
Qed.
Fixpoint ordered source floor xs :=
 match xs with
 | []=>floor<=length source
 | x::rest=>floor<=first x /\ first x<=past x /\ past x<=length source /\
             seam source (first x)=true /\ seam source (past x)=true /\
             ordered source (past x) rest
 end.
Lemma seam_limit source p : seam source p=true ->p<=length source.
Proof.
 unfold seam. destruct (Nat.ltb _ _) eqn:H;[discriminate|]. intro. now apply less_true,le_bool in H.
Qed.
Lemma leaf_start x xs :
 exists z,leaf (x::xs)=Some (first x,z).
Proof.
 unfold leaf. cbn [map collect]. rewrite include_left,reduce.
 destruct (collect None _) as [[a b]|];eexists;reflexivity.
Qed.
Lemma leaf_end x xs :
 before (leaf (x::xs))=match xs with []=>before (single x) | _::_=>before (leaf xs) end.
Proof.
 destruct xs as [|h t];[reflexivity|]. change (before (leaf ([x]++h::t))=before (leaf (h::t))).
 rewrite leaf_join. destruct (leaf_start h t) as [z ->]. reflexivity.
Qed.
Lemma prepend source floor prior x next :
 ordered source floor prior -> before (leaf prior) x=true ->
 (prior=[]->floor<=first x) ->
 ordered source (first x) (x::next) ->
 ordered source floor (prior++x::next).
Proof.
 revert floor. induction prior as [|h t IH];intros floor P B L K.
 - cbn [app ordered] in *. split;[auto|tauto].
 - destruct P as [A [M [D [S [T R]]]]]. cbn [app ordered].
   rewrite leaf_end in B. repeat split;try assumption.
   apply IH;[exact R|destruct t;[reflexivity|exact B]| |exact K].
   intro E. subst t. now apply le_bool.
Qed.
Theorem installed source x l r xs :
 ordered source 0 l -> ordered source 0 r ->
 insert source x l r=Some xs -> ordered source 0 xs.
Proof.
 intros L R. unfold insert. destruct (admit _ _ _ _) eqn:E;[|discriminate].
 intro H. injection H as <-. unfold admit in E.
 apply andb_iff in E as [[A [B C]%andb_iff]%andb_iff [D T]%andb_iff].
 apply le_bool in A. pose proof (seam_limit _ _ C) as Z.
 apply prepend;try assumption;[intros;apply le_0_n|].
 split;[apply le_n|]. split;[exact A|]. split;[exact Z|]. split;[exact B|]. split;[exact C|].
 destruct r as [|h t];[exact Z|]. destruct (leaf_start h t) as [u F].
 rewrite F in T. split;[now apply le_bool|exact (proj2 R)].
Qed.

Inductive Remains:list Note->list Note->Prop:=
 | nil:Remains [] []
 | skip x xs ys:Remains xs ys -> Remains (x::xs) ys
 | keep x xs ys:Remains xs ys -> Remains (x::xs) (x::ys).
Lemma survivors source xs ys :
 Remains xs ys ->forall a b,ordered source a xs -> b<=a ->ordered source b ys.
Proof.
 intro H. induction H;intros a b G L.
 - exact (trans L G).
 - destruct G as [A [B [_ [_ [_ T]]]]]. exact (IHRemains _ _ T (trans L (trans A B))).
 - destruct G as [A [B [Z [U [V T]]]]]. split;[exact (trans L A)|].
   split;[exact B|]. split;[exact Z|]. split;[exact U|]. split;[exact V|].
   exact (IHRemains _ _ T (le_n _)).
Qed.

Inductive History source:list Note->Prop:=
 | open:History source []
 | edit xs ys:History source xs->Remains xs ys->History source ys
 | annotate xs l r x ys:
   History source xs ->Remains xs l ->Remains xs r ->
   insert source x l r=Some ys ->History source ys.
Theorem every_note source xs:History source xs->ordered source 0 xs.
Proof.
 intro H. induction H as [|xs ys P IH R|xs l r x ys P IH L R E].
 - apply le_0_n.
 - exact (survivors _ _ _ R _ _ IH (le_n _)).
 - exact (installed source x l r ys (survivors _ _ _ L _ _ IH (le_n _))
     (survivors _ _ _ R _ _ IH (le_n _)) E).
Qed.
Fixpoint notes xs :=match xs with
 | []=>[]
 | GapBinding.Fixed a z wire _::rest=>note a z wire::notes rest
 | GapBinding.Visible _ _ _ _::rest=>notes rest end.
Fixpoint live ticket xs:=match xs with
 | []=>True
 | GapBinding.Fixed _ _ _ obs::rest | GapBinding.Visible _ _ _ obs::rest=>
    WriteState.unchanged ticket obs /\ live ticket rest end.
Lemma chronology source ticket xs:live ticket xs ->forall floor,
 ordered source floor (notes xs) ->RecoveryBounds.reservations source ticket floor xs.
Proof.
 induction xs as [|[a z w obs|l r f obs] t IH];intros V floor H;[exact H| |].
 - cbn [notes ordered] in H. destruct H as [A [B [C [D [E T]]]]].
   cbn [RecoveryBounds.reservations]. destruct V as [Q K]. auto 10.
 - split;[exact (proj1 V)|exact (IH (proj2 V) _ H)].
Qed.
Theorem derived_grants source ticket xs :
 History source (notes xs) ->live ticket xs ->
 GapProgress.authorizedInputs source ticket 0 (GapBinding.bindRecovery source xs).
Proof.
 intros H L. apply RecoveryBounds.actual_bounds,chronology;[exact L|now apply every_note].
Qed.
Print Assumptions all_levels.
Print Assumptions installed.
Print Assumptions derived_grants.
