(* Connect the structural command to the actual slice publisher. No
   inequality of old and new glyph strings is assumed, and the cut
   may be a single position rather than an extent of visible text. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering StringEditor Native NativeEdit Rank Balance Selection Restriction Damage Bridge Reload IndexedRows ScopeBoundaries OwnerKernel OwnerPath OwnerReplay SemanticProgram SemanticChange ImageLabelProgram ImageLabel ImageNumber RuleOwnerProgram CommandProgram.
Import SemanticProgram.
Require SemanticKernel Commands ParagraphWire BreakProgram.

Inductive Cover (s:Text):nat->list Bound->nat->Prop:=
 | stopHere k: Cover s k [] k
 | nextRow k b more z : k<from b -> from b<past b -> past b<=length s ->
    selected s k (from b-k)=BreakProgram.breaks (from b-k) ->
    Cover s (past b) more z ->Cover s k (b::more) z.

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
