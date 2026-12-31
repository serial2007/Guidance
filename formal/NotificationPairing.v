(* Physical projection for an intact baseline. Qt rows are the observed
   inputs, not a caller-supplied source edit. The first and last raw
   units of a single-column object are derived from the lexical index. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Native NativeEdit StringEditor
  Rendering Selection Notice Restriction QtSliceProgram QtSlices PlanProgram
  DeliveryProgram NotificationFrame SourceRows SourceMarkup LocationLoop
  DelimiterLocation DelimiterCuts DelimiterTrace OwnerPath QtOwnership
  ReceiptCut UnifiedPairing.
Set Implicit Arguments.

Definition range limit before after p l n k r (rest:nat) mo mn :=
  let at_:=p+l in
  route limit (length (before:Text)) (length (after:Text)) at_ (at_+n) p
       (notified (l+n+r) mo) (notified (l+k+r) mn).

Theorem read_and_bind paragraph bs (before:Text) limit p l n k r tail mo mn :
  let view:=wholeRead paragraph bs in
  let at_:=p+l in
  length before=p+l+n+r+tail -> length view=p+l+k+r+tail ->
  Nat.leb (length before) limit=true -> Nat.leb (length view) limit=true ->
  (mo=true -> tail=0) -> (mn=true -> tail=0) -> n<>0 \/ k<>0 ->
  outside before view p (l+n+r) (l+k+r) ->
  retained (equalSlice (selected before) (selected view))
           (receipt at_ n k) p (l+n+r) (l+k+r) None=true ->
  range limit before view p l n k r tail mo mn=Some (gap at_ n at_ k) /\
  splice before at_ n (boundedRead paragraph bs at_ k)=view.
Proof.
  intros view at_ O F L M A B D X G. split.
  - unfold range. rewrite O,F. rewrite O in L. rewrite F in M.
    exact (@qt_to_gap limit p l n k r tail mo mn L M A B D).
  - pose proof (native_extent_exact p (l+n+r) (l+k+r) tail mo mn A B) as E.
    rewrite !assoc,<-O,<-F in E.
    exact (@real_capture paragraph bs before p _ _ _ _ (receipt at_ n k) E X G).
Qed.

(* The external event stream supplies column counts, not source
   offsets. Hidden tokens have zero columns. Multiple columns of a
   single token share the same anchor. *)
Fixpoint columns (count:SourceMarkup.Token->nat) ts :=
  match ts with []=>0 | t::more=>count t+columns count more end.
Fixpoint walk (count:SourceMarkup.Token->nat) (ts:list SourceMarkup.Token) base pos :=
  match ts with
  | []=>None
  | t::more=>if Nat.ltb pos (count t) then Some base
             else walk count more (base+length (slice t)) (pos-count t)
  end.
Definition mapped count ts p :=
  match walk count ts 0 p with
  | Some a=>Some (lookup a (index (fun _=>true) 0 ts))
  | None=>None end.
Lemma walk_to count earlier t later :
  count t=1 -> forall base,
  walk count (earlier++t::later) base (columns count earlier)=
    Some (base+length (flat_map slice earlier)).
Proof.
  intro C. induction earlier as [|x xs IH];intro base.
  - cbn [app columns walk flat_map length]. now rewrite C,zero.
  - cbn [app columns walk flat_map]. rewrite not_beyond_start,sub_plus,IH,length_app,assoc.
    reflexivity.
Qed.

Theorem object_mapping refs raw count earlier t later :
  tokens refs raw=earlier++t::later -> count t=1 ->
  exists tok, mapped count (tokens refs raw) (columns count earlier)=Some tok /\
    complete tok raw (flat_map slice earlier) (slice t) (flat_map slice later).
Proof.
  intros E K. unfold mapped. rewrite E,walk_to by exact K.
  eexists. split;[reflexivity|].
  pose proof (@index_correct refs raw (fun _=>true) earlier t later [] E eq_refl) as H.
  rewrite E in H. exact H.
Qed.

(* A reopened document uses the new delimiter stream. In particular
   deleting an entire object cannot leave even one unit of its raw
   spelling attached to the next occurrence. *)
Theorem single_occurrence previous cfg old refs count earlier t later
    limit p l k r tail mo mn c payload :
  let ts:=tokens refs (units old) in
  ts=earlier++t::later -> count t=1 -> columns count earlier=p+l ->
  Nat.leb (p+l+1+r+tail) limit=true ->
  Nat.leb (p+l+k+r+tail) limit=true ->
  (mo=true -> tail=0) -> (mn=true -> tail=0) ->
  toRaw limit p l 1 k r tail mo mn (length (units old)) (mapped count ts)=Some c ->
  let next:=rewritten old c payload in
  units next=flat_map slice earlier++units payload++flat_map slice later /\
  splice (units next) (beginAt c) (length (units payload)) (slice t)=units old /\
  freshlyPaired previous cfg old next.
Proof.
  intros ts E K P O N A B H next.
  destruct (@object_mapping refs (units old) count earlier t later E K) as [tok [M C]].
  fold ts in M. rewrite P in M.
  destruct (@qt_columns limit p l 1 k r tail mo mn _ _ c O N A B (fun Z=>match Z with end) H)
    as [x [y [L [R [F [T _]]]]]].
  rewrite cancel_end in R. rewrite M in L,R. injection L as L. injection R as R. subst x y.
  destruct C as [_ [_ [_ W]]]. specialize (W (units payload)).
  assert (U:units next=splice (units old) (first tok) (extent tok) (units payload)).
  { unfold next,rewritten. rewrite valid_splice,F,T. reflexivity. }
  split;[rewrite U;exact (proj1 W)|]. split;[rewrite U,F;exact (proj2 W)|].
  apply reparse_document.
Qed.
Print Assumptions read_and_bind.
Print Assumptions object_mapping.
Print Assumptions single_occurrence.
