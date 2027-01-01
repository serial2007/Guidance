(* A source annotation and its enclosing visual renderer describe
   one object. A renderer cannot claim two independent sources. The
   recognition history is cut at every cell, row and table edge. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Rendering Bridge Operations StringEditor NativeEdit Rank Balance Selection
 Restriction ScopeBoundaries Reload WebFormulaProgram ClipboardMath PasteScan.
Require PasteInput DelimiterCuts.
Set Implicit Arguments.

Theorem one_renderer a b block prior child :
 closeFrame a b true true [] block prior [child]=
 prior++[carrier a b (value (body (data child)) (orb block (display (data child))))].
Proof. reflexivity. Qed.
Theorem no_source a b block prior renderer :
 closeFrame a b true renderer [] block prior []=prior.
Proof. unfold closeFrame,owner,PasteFormulaKernel.replace. destruct renderer;apply append_nil. Qed.
Theorem code_literal a b block prior renderer s children :
 closeFrame a b false renderer s block prior children=prior++children.
Proof. reflexivity. Qed.
Theorem preserve_multiple a b block prior renderer s x y more :
 closeFrame a b true renderer s block prior (x::y::more)=prior++x::y::more.
Proof.
 unfold closeFrame,owner,PasteFormulaKernel.replace. destruct renderer,s;reflexivity.
Qed.
Theorem direct_source a b block prior renderer c s :
 closeFrame a b true renderer (c::s) block prior []=prior++[carrier a b (value (c::s) block)].
Proof. reflexivity. Qed.
Theorem wrapping_does_not_duplicate a b d e block pre renderer c s :
 let inner:=closeFrame d e true false (c::s) block [] [] in
 closeFrame a b true renderer [] false pre inner=
 pre++[carrier (if renderer then a else d) (if renderer then b else e) (value (c::s) block)].
Proof. destruct renderer;reflexivity. Qed.

(* Independent specification of the parser-only copy. Each gap is copied
   exactly, including hidden text and every character outside the owner. *)
Inductive Replaced (tag:nat->Text) : nat -> Text -> Text -> list (nat*Value) -> Prop :=
| done i raw : Replaced tag i raw raw []
| chunk i pre source after wire v more : source<>[] ->
  Replaced tag (S i) after wire more ->
  Replaced tag i (pre++source++after) (pre++tag i++wire) ((i,v)::more).
Lemma measured (s:Text) start n : start+n<=length s -> length (selected s start n)=n.
Proof.
 intro L. apply le_bool in L. unfold selected. apply keep_length.
 rewrite consumed;[now apply suffix_fits|exact (leb_chain _ _ _ (le_plus _ _) L)].
Qed.
Lemma partition s a b : a<=b ->
 skipn a s=selected s a (b-a)++skipn b s.
Proof.
 intro H. pose proof (concat_skipn s a (b-a)) as E.
 now rewrite (split_order _ _ (proj1 (le_bool _ _) H)) in E.
Qed.
Theorem assembled raw tag claims : forall from i,
 let '(wire,log):=assemble raw tag i from claims in
 Replaced tag i (skipn from raw) wire log.
Proof.
 induction claims as [|c t IH];intros from i;[constructor|].
 cbn [assemble]. destruct (PasteFormulaKernel.inside _ _ _ _) eqn:H;[|apply IH].
 apply permits in H as [F [W L]].
 pose proof (IH (closing c) (S i)) as T.
 destruct (assemble raw tag (S i) (closing c) t) as [wire more].
 pose proof (le_S_n _ _ (le_S _ _ W)) as K.
 rewrite (partition raw F),(partition raw K). constructor;[|exact T].
 assert (U:opening c+(closing c-opening c)=closing c) by
    (apply split_order;apply le_bool;exact K).
 pose proof (@measured raw (opening c) (closing c-opening c) ltac:(now rewrite U)) as B.
 intros Z. rewrite Z in B. cbn [length] in B. rewrite <-B,<-plus_n_O in U.
 rewrite U in W. exact (Bridge.no_cycle W).
Qed.
Fixpoint rising n (entries:list (nat*Value)) :=
 match entries with []=>True | (i,_)::rest=>n=i /\ rising (S n) rest end.
Theorem occurrence_rank tag i raw wire log :
 Replaced tag i raw wire log -> rising i log.
Proof. intro E. induction E;[exact I|]. split;auto. Qed.
Lemma past_rank n log id v :
 rising n log -> DelimiterCuts.In (id,v) log -> n<=id.
Proof.
 revert n. induction log as [|[k x] l IH];intros n R H;[inversion H|].
 destruct R as [-> K]. destruct H as [H|H];[injection H as -> ->;apply le_n|].
 eapply trans;[apply le_S,le_n|exact (IH _ K ltac:(assumption))].
Qed.
Theorem unique_value log n i v w :
 rising n log -> DelimiterCuts.In (i,v) log -> DelimiterCuts.In (i,w) log -> v=w.
Proof.
 revert n. induction log as [|[k x] t IH];intros n R V W;[inversion V|].
 destruct R as [-> R]. destruct V as [V|V],W as [W|W];try congruence;try (injection V as -> ->);try (injection W as -> ->).
 - exfalso. apply (@Bridge.no_cycle i). eapply past_rank;[exact R|eassumption].
 - exfalso. apply (@Bridge.no_cycle i). eapply past_rank;[exact R|eassumption].
 - exact (IH _ R ltac:(assumption) ltac:(assumption)).
Qed.
Definition commit captured live notices read lanes prefix selected_ suffix :=
 if PasteInput.current captured notices live then
 match flat_map (convertLane read) lanes with
 | []=>prefix++selected_++suffix
 | x::rest=>prefix++x::rest++suffix end
 else prefix++selected_++suffix.
Theorem stale captured live notices read lanes pre old post :
 ~PasteInput.atDestination captured live \/ PasteInput.liveSince notices=false ->
 commit captured live notices read lanes pre old post=pre++old++post.
Proof.
 intros H. unfold commit. destruct (PasteInput.current _ _ _) eqn:C;[|reflexivity].
 apply PasteInput.target_iff in C. intuition congruence.
Qed.
Theorem image_between read earlier later i v :
 flat_map (convertLane read) (earlier++HtmlFormula i v::later)=
 flat_map (convertLane read) earlier++Object v::flat_map (convertLane read) later.
Proof. now rewrite concat_map. Qed.
Print Assumptions assembled.
Print Assumptions unique_value.
Print Assumptions stale.
