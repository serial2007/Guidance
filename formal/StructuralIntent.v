(* Connect the structural command to the actual slice publisher. No
   inequality of old and new glyph strings is assumed, and the cut
   may be a single position rather than an extent of visible text. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering StringEditor Native NativeEdit Rank Balance
 Selection Restriction Damage Bridge Reload IndexedRows ScopeBoundaries
 OwnerKernel OwnerPath OwnerReplay SemanticProgram SemanticChange
 ImageLabelProgram ImageLabel ImageNumber RuleOwnerProgram RuleWrite CommandProgram.
Import SemanticProgram.
Require SemanticKernel Commands ParagraphWire BreakProgram.

Lemma positive_grant a z n :
 SemanticKernel.grant a z n false=true <-> a<z /\ z<=n.
Proof.
 unfold SemanticKernel.grant. cbn [orb]. split.
 - intro H. apply andb_iff in H as [H L]. apply andb_iff in H as [_ Z]. split;apply le_bool;assumption.
 - intros [L Z]. apply andb_iff. split;[apply andb_iff;split|];apply le_bool;auto.
   exact (trans (le_S _ _ (le_n _)) L).
Qed.
Inductive Cover (s:Text):nat->list Bound->nat->Prop:=
 | stopHere k: Cover s k [] k
 | nextRow k b more z : k<from b -> from b<past b -> past b<=length s ->
    selected s k (from b-k)=BreakProgram.breaks (from b-k) ->
    Cover s (past b) more z ->Cover s k (b::more) z.
Lemma gathered s bs :forall a z,SemanticProgram.gather s a bs=Some z ->Cover s a bs z.
Proof.
 induction bs as [|h t IH];intros a z E;cbn [SemanticProgram.gather] in E.
 - injection E as E. subst z. constructor.
 - destruct (andb _ _) eqn:G in E;[|discriminate].
   apply andb_iff in G as [B D]. apply positive_grant in B as [A Z].
   apply andb_iff in D as [L V]. apply le_bool in L.
   constructor;try assumption;[|now apply IH].
   apply lf_only in V. replace (from h-a) with (length (selected s a (from h-a))) at 2;[exact V|].
   assert (H:from h<=length s) by exact (trans (trans (le_S _ _ (le_n _)) A) Z).
   unfold selected. apply keep_length. rewrite Reload.consumed by
    (apply le_bool;exact (trans (trans (le_S _ _ (le_n _)) L) H)). apply sub_le,le_bool,H.
Qed.
Theorem bound_group s h t x :
 bind s (h::t)=Some x ->
 from x=from h /\ from h<past h /\ past h<=length s /\ Cover s (past h) t (past x).
Proof.
 cbn [bind]. destruct (SemanticKernel.grant _ _ _ _) eqn:H;[|discriminate].
 destruct (SemanticProgram.gather _ _ _) eqn:G;[|discriminate].
 intro E. injection E as E. subst x. apply positive_grant in H. repeat split;try tauto.
 now apply gathered.
Qed.
Theorem bound_empty raw at_:
 at_<=length raw -> blankSite raw at_=Some (bound at_ at_).
Proof. intro B. unfold blankSite,SemanticKernel.grant. now rewrite leb_refl,(proj1 (le_bool _ _) B). Qed.
Theorem revision_guard doc basis first last a b :
 SemanticKernel.attached doc basis first last a b=true <->
 doc=true /\ basis=true /\ first=true /\ last=true /\ a=true /\ b=true.
Proof. destruct doc,basis,first,last,a,b;cbn;intuition discriminate. Qed.

Theorem reuse_requires_identity s site data old live :
 choose s site data old live<>data -> live=old /\ live<>[].
Proof.
 unfold choose. destruct (sameOwner _ _) eqn:H;[intros;now apply same_owner_iff|].
 repeat match goal with |-context [andb ?p ?q]=>destruct p;cbn [andb] end;tauto.
Qed.
Lemma nonempty_prefix start text value : value<>[] -> (start:Text)++value++text<>[].
Proof. intro N. destruct start,value;try discriminate;contradiction. Qed.
Theorem command_write cap pre old post wire prior live :
 let source:=pre++old++post in let slot:=bound (length pre) (length pre+length old) in
 (old=[] \/ live<>prior) ->
 length source<=cap -> length (pre++wire++post)<=cap ->
 seam source (length pre)=true -> seam source (length pre+length old)=true ->
 publish cap source slot wire prior live=Some (pre++wire++post) /\
 selected (pre++wire++post) (length pre) (length wire)=wire /\
 splice (pre++wire++post) (length pre) (length wire) old=source.
Proof.
 intros source slot D A B L R.
 assert (F:choose source slot wire prior live=wire).
 { destruct D as [E|E].
   - unfold choose,slot. cbn [from past]. rewrite E. cbn [length]. now rewrite <-plus_n_O,never_self.
   - destruct (sameOwner live prior) eqn:K.
     + apply same_owner_iff in K. tauto.
     + unfold choose. rewrite K. repeat match goal with |-context [andb ?p ?q]=>destruct p;cbn [andb] end;reflexivity. }
 unfold publish. rewrite F. split;[exact (@Commands.full_intent cap pre old post wire A B L R)|].
 split;[apply copy_exact|apply write_exact].
Qed.
Definition observation r glyphs inlineKey:=block glyphs (tag r) inlineKey.
Theorem changed_role cap pre old post wire roleBefore roleNow textA textB attrsA attrsB :
 let source:=pre++old++post in let slot:=bound (length pre) (length pre+length old) in
 let previous:=observation roleBefore textA attrsA in let latest:=observation roleNow textB attrsB in
 (roleBefore<>roleNow \/ textA<>textB \/ attrsA<>attrsB) ->
 length source<=cap -> length (pre++wire++post)<=cap ->
 seam source (length pre)=true -> seam source (length pre+length old)=true ->
 publish cap source slot wire [previous] [latest]=Some (pre++wire++post).
Proof.
 intros source slot previous latest N A B L R.
 assert (F:[latest]<>[previous]).
 { intro H. assert (G:latest=previous) by exact (f_equal (fun xs:list OwnerPath.Block=>match xs with h::_=>h|_=>latest end) H).
   pose proof (f_equal OwnerPath.role G) as E. pose proof (f_equal OwnerPath.glyphs G) as X.
   pose proof (f_equal OwnerPath.inlineKey G) as Y. cbn [latest previous observation role glyphs inlineKey] in E,X,Y.
   assert (K:roleNow=roleBefore) by (apply all_properties,equal_iff;exact E). intuition congruence. }
 exact (proj1 (command_write cap pre old post wire [previous] [latest] (or_intror F) A B L R)).
Qed.
