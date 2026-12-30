(* Compare compact history with an independent machine which stores the
   complete document at every boundary. The unit is unrestricted. A row
   can carry text, formats, objects, attributes and structural ownership.
   Never use the inverse produced by replay as the reference answer. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations NativeEdit Rank Balance StringEditor
 Restriction RefHistoryProgram RefHistory Kernel Transfer SeriesProgram
 SparseReplay SeriesProjection.
Set Implicit Arguments.

Theorem merge_iff h r a b sealed fresh empty :
 splitAt h r true a b sealed fresh empty=false <->
 fresh=false /\ empty=false /\ atRank h=r /\ siblings h=false /\
 geometry h=false /\ version h=false /\ reload h=false /\ foldedWidth h=false /\
 a=1 /\ b=1 /\ nextWidth h=1 /\ closedMode h=sealed.
Proof.
 unfold splitAt,continues.
 split.
 - destruct fresh,empty;try discriminate.
   destruct (orb _ (foldedWidth h)) eqn:B;[discriminate|].
   assert (O:forall x y,orb x y=false -> x=false /\ y=false)
      by (intros [] [];intuition discriminate).
   repeat match goal with H:orb _ _=false|-_=>apply O in H as [? ?] end.
   match goal with H:negb _=false|-_=>destruct (Nat.eqb (atRank h) r) eqn:R;[apply eqb_true in R|discriminate] end.
   cbn [orb negb]. destruct (andb _ _) eqn:G;[|discriminate].
   repeat match goal with H:andb _ _=true|-_=>apply Damage.andb_iff in H as [? ?] end.
   repeat match goal with H:Nat.eqb _ _=true|-_=>apply eqb_true in H end.
   destruct (closedMode h),sealed;intuition discriminate.
 - intros [-> [-> [<- [-> [-> [-> [-> [-> [-> [-> [-> <-]]]]]]]]]]].
   rewrite self_equal. now destruct (closedMode h).
Qed.

Section Model.
Variable A:Type.
Definition Doc:=list A.
Definition Cmd:=list (Span A).
Record State (T:Type) := historyAt { now:Doc; back:list T; future:list T }.
Arguments historyAt {T} _ _ _.
Definition represents (doc:Doc) (cmd:Cmd) (saved:Doc) :=
 cmd<>[] /\ orderedParts (length doc) 0 0 cmd (@permissive A)=true /\
 replayParts cmd doc=saved.
Inductive trail : Doc -> list Cmd -> list Doc -> Prop :=
 | bottom : forall d, trail d [] []
 | push : forall d cmd old tail rest, represents d cmd old ->
          trail old tail rest -> trail d (cmd::tail) (old::rest).
Definition matches (real:State Cmd) (spec:State Doc) :=
 now real=now spec /\ trail (now real) (back real) (back spec) /\
 trail (now real) (future real) (future spec).

Lemma trim cap d xs ys :
 trail d xs ys -> trail d (firstn cap xs) (firstn cap ys).
Proof.
 intro T. revert cap. induction T;intros [|n];cbn;constructor;auto.
Qed.
Lemma inverse_edge d cmd old :
 represents d cmd old -> represents old (captureInverse 0 0 cmd d) d.
Proof.
 intros [N [H <-]]. pose proof (proj1 (every_accepted d cmd (@permissive A) H)) as [R [_ C]].
 split;[destruct cmd;[contradiction|discriminate]|]. auto.
Qed.
Lemma selected_edge d xs ys cmd rest old tail :
 trail d xs ys -> xs=cmd::rest -> ys=old::tail ->
 represents d cmd old /\ trail old rest tail.
Proof. intros T -> ->. now inversion T. Qed.

Definition reverse {T} (s:State T) := historyAt (now s) (future s) (back s).
Lemma flip s t : matches s t -> matches (reverse s) (reverse t).
Proof. unfold matches,reverse;cbn;tauto. Qed.

Definition checkedMove cap permit (s:State Cmd) :=
 let '(ok,d,remain,moved):=dispatch (now s) permit (back s) (future s) in
 if ok then historyAt d remain (firstn cap moved) else s.
Definition move cap := checkedMove cap (@permissive A).
Lemma refused_step cap permit (s:State Cmd) cmd rest :
 back s=cmd::rest -> orderedParts (length (now s)) 0 0 cmd permit=false ->
 checkedMove cap permit s=s.
Proof.
 intros H F. unfold checkedMove. rewrite H. unfold Cmd,Doc in *.
 now rewrite rejected_atomic by assumption.
Qed.
Definition pop cap (t:State Doc) :=
 match back t with
 | []=>t
 | x::xs=>historyAt x xs (firstn cap (now t::future t)) end.
Theorem move_matches cap s t :
 matches s t -> matches (move cap s) (pop cap t).
Proof.
 destruct s as [d xs ys],t as [d' us vs]. intros [E [P F]]. cbn in E,P,F. subst d'.
 inversion P as [|? cmd old rest tail Edge Past];subst.
 - unfold move,checkedMove,pop. cbn [now back future dispatch nativeTransfer].
   change (historyStep true false) with false. exact (conj eq_refl (conj P F)).
 - destruct Edge as [N [C R]]. unfold move,checkedMove,pop. cbn [now back future].
   unfold Cmd,Doc in *.
   rewrite (proj1 (@successful_inverse A d cmd (@permissive A) rest ys N C)).
   unfold matches. cbn [now back future]. split;[exact R|]. split;[now rewrite R|].
   apply trim. constructor;[apply inverse_edge;repeat split;auto|assumption].
Qed.

(* Every successful C++ admission result induces the same transition
   as the data-independent machine. An ownership failure leaves the
   compact state intact, so the reference must not pop either. *)
Theorem checked_same cap permit s t cmd rest :
 matches s t -> back s=cmd::rest ->
 orderedParts (length (now s)) 0 0 cmd permit=true ->
 checkedMove cap permit s=move cap s.
Proof.
 intros [_ [T _]] E P. rewrite E in T.
 inversion T as [|? ? old ? prior Edge _];subst.
 destruct Edge as [N [R _]]. unfold move,checkedMove. rewrite E. unfold Doc,Cmd in *.
 rewrite (proj1 (@successful_inverse A (now s) cmd permit rest (future s) N P)).
 rewrite (proj1 (@successful_inverse A (now s) cmd (@permissive A) rest (future s) N R)).
 reflexivity.
Qed.

(* Valid windows are relative to the original document. The newly
   installed payloads can be arbitrary. Widths on either side are positive
   because even an empty Qt document has one block. *)
Definition transition (d:Doc) (q:Schedule A) :=
 d=unitsAt Old q /\ windows q Old Final 0<>[] /\
 legalPlan q Old Final 0 0 (@permissive A).
Definition record cap (s:State Cmd) q :=
 historyAt (applyDescending q 0 (now s))
   (firstn cap (storeAll (now s) (windows q Old Final 0)::back s)) [].
Definition save cap (t:State Doc) next :=
 historyAt next (firstn cap (now t::back t)) [].
Theorem record_matches cap s t q :
 matches s t -> transition (now s) q ->
 matches (record cap s q) (save cap t (unitsAt Final q)).
Proof.
 intros [D [P F]] [H [N G]]. unfold matches,record,save. cbn [now back future].
 assert (Live:applyDescending q 0 (now s)=unitsAt Final q).
 { rewrite H. exact (installed_rows q []). }
 rewrite Live. split;[reflexivity|]. split;[|constructor]. apply trim. rewrite <-D.
 constructor;[|exact P]. rewrite H. unfold represents.
 pose proof (actual_snapshot q Old Final []) as K. cbn [app length] in K. rewrite K.
 split;[destruct q;[contradiction|discriminate]|]. split.
 - exact (plan_ready q Old Final 0 0 (@permissive A) G).
 - exact (replay_exact q Old Final []).
Qed.

(* Coalescing retains the earliest saved row(s), even if the current
   paragraph has changed many times or has the same visible text. *)
Definition continueWith {T} (s:State T) doc := historyAt doc (back s) [].
Lemma replace_one (pre:Doc) x post old :
 replayParts [span (length pre) old 1] (pre++x::post)=pre++old++post.
Proof.
 cbn [replayParts rank prior replacing]. rewrite read_prefix.
 change (skipn (length pre+1) (pre++x::post)) with
  (skipn (length pre+length [x]) (pre++[x]++post)).
 rewrite <-length_app,(app_assoc pre [x] post),read_after. reflexivity.
Qed.
Theorem coalesce s t pre x y post old tail h sealed fresh :
 matches s t -> now s=pre++x::post ->
 back s=[span (atRank h) old (nextWidth h)]::tail ->
 splitAt h (length pre) true 1 1 sealed fresh false=false ->
 matches (continueWith s (pre++y::post)) (continueWith t (pre++y::post)).
Proof.
 intros [_ [P _]] D K M. apply merge_iff in M.
 destruct M as [_ [_ [I [_ [_ [_ [_ [_ [_ [_ [W _]]]]]]]]]]].
 rewrite I,W in K. rewrite D,K in P.
 inversion P as [|? ? saved ? rest Edge Past];subst.
 unfold matches,continueWith. cbn [back future now]. rewrite K,<-H2.
 split;[reflexivity|]. split;[|constructor]. constructor;[|exact Past].
 destruct Edge as [N [C R]]. split;[exact N|]. split.
 - rewrite length_app in C|-*. exact C.
 - now rewrite replace_one in R|-*.
Qed.

(* Every finite sequence of successful transitions, refused operations,
   clean rebindings and arbitrary changes of the history limits. *)
Inductive event : State Cmd -> State Doc -> State Cmd -> State Doc -> Prop :=
 | commit : forall s t cap q, transition (now s) q ->
       event s t (record cap s q) (save cap t (unitsAt Final q))
 | extend : forall s t pre x y post old tail h sealed fresh,
       now s=pre++x::post -> back s=[span (atRank h) old (nextWidth h)]::tail ->
       splitAt h (length pre) true 1 1 sealed fresh false=false ->
       event s t (continueWith s (pre++y::post)) (continueWith t (pre++y::post))
 | undo : forall s t cap, event s t (move cap s) (pop cap t)
 | redo : forall s t cap, event s t (reverse (move cap (reverse s))) (reverse (pop cap (reverse t)))
 | accepted : forall s t cap guard cmd rest,
       back s=cmd::rest -> orderedParts (length (now s)) 0 0 cmd guard=true ->
       event s t (checkedMove cap guard s) (pop cap t)
 | acceptedForward : forall s t cap guard cmd rest,
       future s=cmd::rest -> orderedParts (length (now s)) 0 0 cmd guard=true ->
       event s t (reverse (checkedMove cap guard (reverse s))) (reverse (pop cap (reverse t)))
 | refusedForward : forall s t cap guard cmd rest,
       future s=cmd::rest -> orderedParts (length (now s)) 0 0 cmd guard=false ->
       event s t (reverse (checkedMove cap guard (reverse s))) t
 | refused : forall s t cap guard cmd rest,
       back s=cmd::rest -> orderedParts (length (now s)) 0 0 cmd guard=false ->
       event s t (checkedMove cap guard s) t
 | reset : forall s t d, event s t (historyAt d [] []) (historyAt d [] [])
 | limit : forall s t a b, event s t
       (historyAt (now s) (firstn a (back s)) (firstn b (future s)))
       (historyAt (now t) (firstn a (back t)) (firstn b (future t))).
Theorem one_event s t u v : event s t u v -> matches s t -> matches u v.
Proof.
 intros H R. destruct H.
 - now apply record_matches.
 - eapply coalesce; eauto.
 - now apply move_matches.
 - apply flip,move_matches,flip,R.
 - rewrite (checked_same cap guard R H H0). now apply move_matches.
 - replace (checkedMove cap guard (reverse s)) with (move cap (reverse s)) by (symmetry;exact (checked_same cap guard (flip R) H H0)). apply flip,move_matches,flip,R.
 - replace (checkedMove cap guard (reverse s)) with (reverse s) by (symmetry;exact (refused_step cap guard (reverse s) H H0)). exact R.
 - rewrite (refused_step cap guard s H H0). exact R.
 - repeat split;constructor.
 - destruct R as [D [P F]]. split;[exact D|]. split;apply trim;assumption.
Qed.
Inductive trace : State Cmd -> State Doc -> State Cmd -> State Doc -> Prop :=
 | nilTrace : forall s t, trace s t s t
 | more : forall s t a b u v,event s t a b -> trace a b u v -> trace s t u v.
Theorem any_trace s t u v :
 trace s t u v -> matches s t -> matches u v.
Proof. intro H. induction H;auto. intro R. apply IHtrace. eapply one_event;eauto. Qed.
Theorem cold_trace d u v : trace (historyAt d [] []) (historyAt d [] []) u v ->
 now u=now v /\ trail (now u) (back u) (back v) /\ trail (now u) (future u) (future v).
Proof. intro T. apply (any_trace T). repeat split;constructor. Qed.
End Model.
Print Assumptions merge_iff.
Print Assumptions one_event.
Print Assumptions cold_trace.
