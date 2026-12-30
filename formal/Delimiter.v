(* The recognizer acts on an owned run, not on a suffix found by
   searching the document. In particular, a literal paste cannot put
   it in the state reached by two consecutive delimiter keystrokes. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations StringEditor NativeEdit Restriction MarkupProgram
  Automatic DraftProgram FormulaDraft DelimiterProgram.
Set Implicit Arguments.

Definition marker stage : Text :=
  match stage with Idle=>[] | Single=>[96] | Double=>(96::96::[]) | Money=>[36] end.
Definition next action key :=
  match action with
  | Begin=>match key with Backtick=>Single | Dollar=>Money | TextKey=>Idle end
  | Extend=>Double
  | _=>Idle
  end.
Definition erases action :=
  match action with Fence | Inline | Math=>true | _=>false end.

Theorem exact_fence pending key block edge special escaped available :
  decide pending key block edge special escaped available=Fence <->
    pending=Double /\ key=Backtick /\ edge=true /\ special=false /\ escaped=false.
Proof.
  split.
  - unfold decide. destruct special,escaped;try discriminate.
    destruct pending,key;destruct block,edge;cbn;try discriminate;
      try (destruct available;discriminate);auto.
  - intros [-> [-> [-> [-> ->]]]]. now destruct block.
Qed.

Theorem exact_inline pending key block edge special escaped available :
  decide pending key block edge special escaped available=Inline <->
    pending=Single /\ key<>Backtick /\ block=false /\ special=false /\ escaped=false.
Proof.
  split.
  - unfold decide. destruct special,escaped;try discriminate.
    destruct pending,key,block,edge;cbn;try discriminate;
      try (destruct available;discriminate);intuition discriminate.
  - intros [-> [K [-> [-> ->]]]]. destruct key;cbn;congruence.
Qed.

Theorem exact_formula pending key block edge special escaped available :
  decide pending key block edge special escaped available=Math <->
    pending=Money /\ block=false /\ available=true /\ special=false /\ escaped=false.
Proof.
  split.
  - unfold decide. destruct special,escaped;try discriminate.
    destruct pending,key,block,edge;cbn;try discriminate;
       destruct available;try discriminate;auto.
  - intros [-> [-> [-> [-> ->]]]]. reflexivity.
Qed.

Definition advance stage key block edge :=
  next (decide stage key block edge false false false) key.
Theorem consecutive_ticks block :
  let one := advance Idle Backtick block true in
  let two := advance one Backtick block true in
  marker one=[96] /\ marker two=(96::96::[]) /\
  decide two Backtick block true false false false=Fence /\
  next Fence Backtick=Idle.
Proof. destruct block;repeat split. Qed.

Theorem two_have_owner pending key block edge special escaped available :
  next (decide pending key block edge special escaped available) key=Double ->
  pending=Single /\ key=Backtick.
Proof.
  unfold decide. destruct special,escaped;try discriminate.
  destruct pending,key,block,edge;cbn;try discriminate;
    try (destruct available;discriminate);auto.
Qed.

Theorem exact_pending pending key block edge special escaped available payload :
  let action:=decide pending key block edge special escaped available in
  let after:=next action key in
  let units:=match key with Backtick=>[96] | Dollar=>[36] | TextKey=>payload end in
  after<>Idle -> exists kept, marker pending++units=kept++marker after.
Proof.
  unfold decide. destruct special,escaped;cbn;try congruence.
  destruct pending,key,block,edge;cbn;try congruence;
    try (destruct available;cbn;congruence);
    intros;first [exists []; reflexivity | exists (96::96::[]); reflexivity].
Qed.

Theorem fence_owner earlier line rest right stage key block table finalRow special escaped available :
  let edge:=fenceAtCaret block table (Nat.eqb (length rest) 0) finalRow in
  let pos:=length ((earlier++line)++marker stage) in
  let old:=(earlier++line)++marker stage++rest++right in
  decide stage key block edge special escaped available=Fence ->
  key=Backtick /\ rest=[] /\ (block=true -> finalRow=true) /\
  (block=false -> table=false) /\
  old=(earlier++line)++(96::96::[])++right /\
  forall out, splice old (pos-2) 2 out=(earlier++line)++out++right.
Proof.
  intros edge pos old H. apply exact_fence in H as [T [K [G _]]].
  unfold edge in G. pose proof (@end_is_caret line rest block table finalRow G) as [R _].
  apply whole_edge in G as [_ G]. subst stage key rest.
  split;[reflexivity|]. split;[reflexivity|].
  split;[destruct G as [[-> F]|[-> _]];congruence|].
  split;[destruct G as [[-> _]|[-> F]];congruence|].
  split;[reflexivity|]. intro out. unfold pos,old. rewrite length_app.
  cbn [marker length app]. rewrite cancel_end. apply (@write_exact _ (96::96::[]) _ _).
Qed.
Print Assumptions exact_fence.
Print Assumptions exact_formula.
Print Assumptions exact_inline.
Print Assumptions consecutive_ticks.
Print Assumptions two_have_owner.
Print Assumptions exact_pending.
Print Assumptions fence_owner.
