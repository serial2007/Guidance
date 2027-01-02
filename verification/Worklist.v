(* A structural reduction for LIFO walks over finite ordered trees.
   The extracted expressions decide what to schedule, prune and pass
   to a child. The rule never enumerates trees or chooses a path. *)
Require Export Code.
Local Open Scope bool_scope.
Inductive Test:=hit|inherited|setting|literal (b:bool)|neg (a:Test)|
 both (a b:Test)|either (a b:Test)|equalTo (a b:Test).
Record Walk:=walk {queueResult:Test; prune:Test; childState:Test}.
Fixpoint evaluate t tag up mode :=
 match t with
 | hit=>tag | inherited=>up | setting=>mode | literal b=>b
 | neg a=>negb (evaluate a tag up mode)
 | both a b=>evaluate a tag up mode && evaluate b tag up mode
 | either a b=>evaluate a tag up mode || evaluate b tag up mode
 | equalTo a b=>(if evaluate a tag up mode then evaluate b tag up mode else negb (evaluate b tag up mode))
 end.
Section Ordered.
Variable A:Type.
Variable policy:Walk.
Variable mode:bool.
Inductive Forest:=empty | consTree (key:option A) (children siblings:Forest).
Inductive Job:=scan (up:bool) (xs:Forest)|deliver (item:A).
Definition enabled key up term :=
 evaluate term (match key:option A with Some _=>true|None=>false end) up mode.
Definition later key up (k:list Job) :=
 match key with
 | None=>k
 | Some x=>if enabled key up (queueResult policy) then deliver x::k else k end.
Definition expand key up kids k :=
 let waiting:=later key up k in
 if enabled key up (prune policy) then waiting
 else scan (enabled key up (childState policy)) kids::waiting.
(* The head is the next work item. A reverse append of the children
   leaves the first child on top, above the delayed return marker. *)
Inductive Executes:list Job->list A->Prop:=
 | done:Executes [] []
 | output x k rest:Executes k rest->Executes (deliver x::k) (x::rest)
 | skip up k rest:Executes k rest->Executes (scan up empty::k) rest
 | take key up kids peers k rest:
    Executes (expand key up kids (scan up peers::k)) rest->
    Executes (scan up (consTree key kids peers)::k) rest.

Fixpoint project up xs (tail:list A):list A :=
 match xs with
 | empty=>tail
 | consTree key kids peers=>
   let right:=project up peers tail in
   let out:=match key with
      Some x=>if enabled key up (queueResult policy) then x::right else right
     |None=>right end in
   if enabled key up (prune policy) then out
   else project (enabled key up (childState policy)) kids out end.
Fixpoint pending xs :=
 match xs with []=>[] | deliver x::k=>x::pending k
 | scan up trees::k=>project up trees (pending k) end.
Lemma fold_sound k out:Executes k out->pending k=out.
Proof.
 intro E. induction E;cbn [pending project];try congruence.
 rewrite <-IHE. unfold expand,later.
 destruct (enabled _ _ (prune _)),key;cbn [pending];try reflexivity;
 destruct (enabled _ _ (queueResult _));reflexivity.
Qed.
Lemma scan_total xs:forall up k rest,Executes k rest->
 Executes (scan up xs::k) (project up xs rest).
Proof.
 induction xs as [|key kids IK peers IR];intros up k rest R.
 - now apply skip.
 - apply take. cbn [project]. unfold expand.
   pose proof (IR up k rest R) as P.
   destruct (enabled _ _ (prune _));[|apply IK];unfold later;
    destruct key as [x|];try assumption;
    destruct (enabled _ _ (queueResult _));auto using output.
Qed.
Theorem exact_order xs up out: Executes (scan up xs::[]) out <->project up xs []=out.
Proof.
 split;[apply fold_sound|intro E;subst out;apply scan_total;constructor].
Qed.

(* The positions of all emitted keys are derived by running the
   prefix automaton on ancestor labels. No uniqueness of values. *)
Definition follow (current:option bool) (k:option A) :=
 match current with None=>None|Some up=>
 if enabled k up (prune policy) then None
 else Some (enabled k up (childState policy)) end.
Fixpoint stateAfter (current:option bool) ancestors:option bool :=
 match ancestors with []=>current|k::t=>stateAfter (follow current k) t end.
Fixpoint flatten (ancestors:list (option A)) trees tail:list (list (option A)*A) :=
 match trees with
 | empty=>tail
 | consTree key children siblings=>
   let next:=flatten ancestors siblings tail in
   let output:=match key with None=>next|Some x=>(ancestors,x)::next end in
   flatten (ancestors++(key::[])) children output end.
Fixpoint accepted up paths tail :=
 match paths with
 | []=>tail
 | (ancestors,x)::t=>
   let rest:=accepted up t tail in
   match stateAfter (Some up) ancestors with
   | None=>rest
   | Some flag=>if enabled (Some x) flag (queueResult policy) then x::rest else rest end end.
Lemma appendPath prefix state k:
 stateAfter state (prefix++(k::[]))=follow (stateAfter state prefix) k.
Proof.
 revert state;induction prefix;intros;cbn [app stateAfter];auto.
Qed.
Lemma visible up trees:forall ancestors rest tail,
 accepted up (flatten ancestors trees rest) tail=
 match stateAfter (Some up) ancestors with
 | None=>accepted up rest tail
 | Some flag=>project flag trees (accepted up rest tail) end.
Proof.
 induction trees as [|key kids L peers R];intros ancestors rest tail;cbn [flatten].
 - destruct (stateAfter _ _);reflexivity.
 - rewrite L,appendPath. destruct key;cbn [accepted];rewrite R;
    destruct (stateAfter _ _) as [flag|];cbn [follow project];try reflexivity;
    destruct (enabled _ _ (prune _));reflexivity.
Qed.
Theorem all_paths trees up out:
 Executes (scan up trees::[]) out <->accepted up (flatten [] trees []) []=out.
Proof. rewrite visible. exact (exact_order _ _ _). Qed.
End Ordered.
Print Assumptions all_paths.

(* A node with no key has no output of its own. If the symbolic
   transition leaves the scope unchanged, inserting any number of
   those nodes cannot change the ordered projection. *)
Fixpoint enclose {A} n (xs:Forest A) :=
 match n with O=>xs | S k=>consTree A None (enclose k xs) (empty A) end.
Lemma transparent A p mode up:
 enabled A mode None up (prune p)=false->
 enabled A mode None up (childState p)=up->
 forall n xs out,Executes A p mode (scan A up (enclose n xs)::[]) out <->
 Executes A p mode (scan A up xs::[]) out.
Proof.
 intros N C n xs out.
 assert (Eq:project A p mode up (enclose n xs) []=project A p mode up xs []).
 { induction n;[reflexivity|]. cbn [enclose project]. now rewrite N,C. }
 split;intro H;apply exact_order in H;apply exact_order;congruence.
Qed.
