(* Display math consumes ASCII padding only when it owns the line.
   Resuming at that position must produce the same subsequent receipts
   at exactly the same absolute coordinates as walking every unit. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Bridge Selection Restriction Damage Reload ScopeBoundaries InlineProgram InlineScope
 MathProgram MathScope MathKernel SourceLex SourceMarkup ContainerProgram
 FormulaReceiptsProgram FormulaReceipts CellShieldProgram SearchState.
Require ImageTarget MergedRanges.

Fixpoint ascii (s:Text) :Prop:= match s with
 | []=>True|c::t=>(c=32 \/ c=9) /\ ascii t end.
Lemma pad_iff c:pad c=true <-> c=32 \/ c=9.
Proof.
 unfold pad,horizontal. split.
 - destruct (Nat.eqb c 32) eqn:A;[left;now apply eqb_true|].
   intro H. right. now apply eqb_true.
 - intros [-> | ->];reflexivity.
Qed.
Lemma cut s:exists padding,s=padding++dropWhile pad s /\ ascii padding.
Proof.
 induction s as [|c t IH];[exists [];now split|].
 cbn [dropWhile]. destruct (pad c) eqn:P.
 - destruct IH as [p [A B]]. exists (c::p). split;[exact (f_equal (cons c) A)|].
   split;[now apply pad_iff|exact B].
 - exists []. now split.
Qed.
Theorem output_only_padding display left_ rest:
 exists p,rest=p++resume display left_ rest /\ ascii p /\
   (p<>[] ->display=true /\ alone left_ rest=true /\ atBreak (resume display left_ rest)=true).
Proof.
 unfold resume. destruct (andb _ _) eqn:B.
 - destruct (cut rest) as [p [A C]]. exists p. split;[exact A|]. split;[exact C|].
   intro N. apply andb_iff in B as [D H]. split;[assumption|]. split;[assumption|].
   now apply andb_iff in H as [_ H].
 - exists []. split;[reflexivity|]. split;[exact I|tauto].
Qed.
Lemma projection xs p rest:
 originalUnits xs=p++rest -> ascii p ->
 exists t,shielded xs=p++t /\ length t=length rest.
Proof.
 revert xs. induction p as [|c p IH];intros xs E H.
 - exists (shielded xs). split;[reflexivity|]. cbn [app] in E. subst rest.
   unfold shielded,originalUnits. now rewrite !map_length.
 - destruct xs as [|[x a b] xs];[discriminate|].
   change (x::originalUnits xs=c::(p++rest)) in E.
   injection E as -> E. destruct H as [F H].
   destruct (IH _ E H) as [t [A B]]. exists t. split;[|assumption].
   change (syntaxUnit a b c::shielded xs=c::p++t).
   rewrite A. destruct F as [-> | ->];now destruct a,b.
Qed.
Lemma skip_padding p:ascii p ->
 forall fuel base raw syntax,
 reference (length p+fuel) base (p++raw) (p++syntax)=reference fuel (base+length p) raw syntax.
Proof.
 induction p as [|c p IH];intros H fuel base raw syntax.
 - cbn [length]. now rewrite <-plus_n_O.
 - destruct H as [V B]. cbn [length]. rewrite <-plus_n_Sm.
   specialize (IH B fuel (S base) raw syntax).
   replace (S (base+length p)) with (S base+length p) by reflexivity.
   rewrite <-IH. destruct V as [-> | ->];cbn [length app Nat.add reference].
   all: change (reference (length p+fuel) (base+1) (p++raw) (p++syntax)=reference (length p+fuel) (S base) (p++raw) (p++syntax));
        now rewrite <-plus_n_Sm,<-plus_n_O.
Qed.

Definition hits base raw syntax state :=
 fst (runField (length syntax) state base raw syntax).
Lemma agrees base raw syntax state: Safe base syntax state ->
 hits base raw syntax state=reference (length syntax) base raw syntax.
Proof.
 intro H. pose proof (field_run (length syntax) base raw syntax state (le_n _) H) as P.
 unfold hits. destruct (runField _ _ _ _ _) as [out final]. exact (proj1 P).
Qed.
Theorem absolute_resume display before xs base state :
 let raw:=originalUnits xs in let syntax:=shielded xs in
 let rest:=resume display before raw in let n:=length raw-length rest in
 Safe base syntax state ->
 raw=firstn n raw++rest /\ ascii (firstn n raw) /\
 length (skipn n syntax)=length rest /\
 Safe (base+n) (skipn n syntax) state /\
 hits base raw syntax state=hits (base+n) rest (skipn n syntax) state.
Proof.
 intros raw syntax rest n H.
 destruct (output_only_padding display before raw) as [p [E [A B]]].
 fold rest in E. destruct (projection xs p rest E A) as [t [F L]]. fold syntax in F.
 assert (J:n=length p).
 { unfold n. rewrite E,length_app. rewrite comm. apply sub_plus. }
 rewrite J. assert (R:Safe (base+length p) t state) by (apply advance;now rewrite <-F).
 rewrite E,F,keep_prefix,drop_prefix.
 split;[reflexivity|]. split;[exact A|]. split;[exact L|]. split;[exact R|].
 rewrite (agrees _ _ _ _ R),agrees by now rewrite <-F. rewrite length_app. now apply skip_padding.
Qed.

(* The right-to-left output trim is the mirror of the input skip.
   It cannot drop any authored non-ASCII space, nor cross an LF. *)
Definition chop out:=reverseText (dropWhile pad (reverseText out)).
Theorem both_edges before after:
 exists leading trailing,
 before=chop before++leading /\ after=trailing++dropWhile pad after /\
 ascii (reverseText leading) /\ ascii trailing.
Proof.
 destruct (cut (reverseText before)) as [a [A B]]. destruct (cut after) as [b [C D]].
 exists (reverseText a),b. split.
 - unfold chop. rewrite <-ImageTarget.back_join,<-A. symmetry. apply ImageTarget.back_twice.
 - rewrite ImageTarget.back_twice. auto.
Qed.
Print Assumptions absolute_resume.
Print Assumptions both_edges.
