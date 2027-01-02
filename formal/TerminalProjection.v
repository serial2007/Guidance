(* The C++ recovery and paragraph commands share a physical cut. The
   first write has zero width. A subsequent write may own its spelling,
   but cannot acquire the unedited suffix merely by gaining characters. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Native Operations Rendering StringEditor NativeEdit Rank Selection
 Restriction Balance Damage Adjacent Bridge CommandProgram Commands PaddingProgram ParagraphKernel.
Require Reload InputMethod PageProvenance OwnerPath SemanticProgram BlankOwner StructuralIntent.
Record Span:=span {
 low:nat; fence:bool; display:bool; atEnd:bool; bodyEnd:bool;
 visibleSpace:bool; attached:bool; literal:bool
}.
Definition endOf old s :=
 if narrow (fence s) (display s) (atEnd s) (bodyEnd s)
           (visibleSpace s) (attached s) (literal s)
 then PaddingProgram.bound old (low s) else length old.
Inductive Destination:=
 | EmptySite
 | Owned (window:Span) (prior live:list OwnerPath.Block).
Record Publication:=publication {limit:nat; destination:Destination; rendered:Text}.
Definition physical old x :=
 match destination x with
 | EmptySite=>insertAt (limit x) old (PaddingProgram.initial old) (rendered x)
 | Owned window prior live=>
   SemanticProgram.publish (limit x) old (SemanticProgram.bound (low window) (endOf old window))
     (rendered x) prior live end.
Definition grant old x :=
 match destination x with
 | EmptySite=>let i:=PaddingProgram.initial old in (i,i,rendered x)
 | Owned window prior live=>
   let a:=low window in let z:=endOf old window in
   (a,z,SemanticProgram.choose old (SemanticProgram.bound a z) (rendered x) prior live) end.

(* Characterize the cut at which the descending C++ loop stops.
   The first non-padding unit on its left cannot be consumed. *)
Lemma scan_end raw fuel:forall n lower,n<=fuel->lower<=n->
 let at_:=scan fuel lower raw n in
 lower<=at_ /\ at_<=n /\
 (forall k,at_<=k->k<n->horizontal (get raw k)=true) /\
 (at_=lower \/ horizontal (get raw (at_-1))=false).
Proof.
 induction fuel as [|fuel IH];intros n lower N L.
 - inversion N;subst. inversion L;subst. cbn. repeat split;auto;intros;inversion H0.
 - cbn [scan]. destruct (andb _ _) eqn:G.
   + apply andb_iff in G as [A H]. apply le_bool in A.
     destruct n;[inversion A|]. cbn [Nat.sub] in *;rewrite <-plus_n_O in * || idtac.
     assert (B:n-0=n) by now destruct n. rewrite B in *.
     destruct (IH n lower (le_S_n _ _ N) (le_S_n _ _ A)) as [R [Q [V W]]].
     split;[exact R|]. split;[now apply le_S|]. split;[|exact W].
     intros k K U. destruct (Adjacent.before_or_at k n) as [P|P].
     * exact (V k K P).
     * rewrite (both_way P (le_S_n _ _ U)) in H;assumption.
   + split;[assumption|]. split;[apply le_n|]. split.
     * intros k K U. exfalso. exact (Bridge.no_cycle (trans U K)).
     * destruct (Nat.ltb lower n) eqn:B.
       -- cbn in G. now right.
       -- left. exact (both_way (proj2 (le_bool _ _) (less_true _ _ B)) L).
Qed.
Definition retained old x next :=
 let '(a,z,value):=grant old x in
 next=firstn a old++value++skipn z old /\
 match destination x with
 | EmptySite=>
     (forall k,z<=k->k<length old->horizontal (get old k)=true) /\
     (z=0 \/ horizontal (get old (z-1))=false)
 | Owned window _ _=>forall k,z<=k->k<length old->horizontal (get old k)=true
 end.
Lemma slice old cap a z value next:
 publishSlice cap old (Offset a) (Offset z) value=Some next->
 next=firstn a old++value++skipn z old.
Proof.
 rewrite Commands.arbitrary_slice. cbn [Commands.expected]. destruct (andb _ _);
   [now injection 1|discriminate].
Qed.
Theorem exact old x next:physical old x=Some next->retained old x next.
Proof.
 destruct x as [cap [|window prior live] value];cbn [physical grant retained destination limit rendered].
 - intro W. split;[exact (slice _ _ _ _ _ _ W)|].
   exact (proj2 (proj2 (scan_end old (length old) _ _ (le_n _) (le_0_n _)))).
 - unfold SemanticProgram.publish;cbn [SemanticProgram.from SemanticProgram.past].
   intro W. split;[exact (slice _ _ _ _ _ _ W)|].
   unfold endOf,PaddingProgram.bound. destruct (narrow _ _ _ _ _ _ _);
   [destruct (Nat.ltb _ _) eqn:B|];intros k K R;
    try solve [exfalso;exact (Bridge.no_cycle (trans R K))].
   destruct (Nat.leb (low window) (length old)) eqn:L.
   + apply le_bool in L. exact (proj1 (proj2 (proj2 (scan_end old (length old) _ _ (le_n _) L))) k K R).
   + rewrite Commands.arbitrary_slice in W. cbn [Commands.expected] in W.
     destruct (andb _ _) eqn:Q;[|discriminate].
     apply andb_iff in Q as [Q _]. apply andb_iff in Q as [A Z].
     rewrite (leb_chain _ _ _ A Z) in L;discriminate.
Qed.

(* Recover the raw input by undoing the *published* insertion. For a
   paragraph replacement the saved old bytes are used, never text from
   the displayed selection. *)
Definition reversible old receipt next:Prop :=
 match receipt with
 | None=>True
 | Some x=>match destination x with
   | EmptySite=>splice next (PaddingProgram.initial old) (length (rendered x)) []=old
   | Owned window prior live=>
     forall prefix hidden rest,
       old=prefix++hidden++rest ->
       low window=length prefix ->endOf old window=length prefix+length hidden ->
       (hidden=[] \/ live<>prior)->
       selected next (low window) (length (rendered x))=rendered x /\
       splice next (low window) (length (rendered x)) hidden=old
   end end.
Lemma facts cap s a z value next:
 publishSlice cap s (Offset a) (Offset z) value=Some next->
 a<=z /\ z<=length s /\ length s<=cap /\ length next<=cap /\
 seam s a=true /\ seam s z=true.
Proof.
 rewrite Commands.arbitrary_slice;cbn [Commands.expected].
 destruct (andb _ _) eqn:B;[|discriminate]. injection 1 as <-.
 repeat match goal with H: andb _ _=true |- _=>apply andb_iff in H;destruct H end.
 assert (K:Nat.leb a (length s)=true) by (eapply leb_chain;eassumption).
 rewrite !length_app,Reload.keep_length by assumption.
 rewrite Reload.consumed by assumption.
 repeat match goal with H:Nat.leb _ _=true |- _ =>apply le_bool in H end.
 repeat split;try assumption.
 match goal with L:length s-(z-a)+length value<=cap |- _=>
  replace (a+(length value+(length s-z))) with (length s-(z-a)+length value);[exact L|] end.
 assert (Y:z-a<=length s) by (eapply trans;[apply InputMethod.decrease|assumption]).
 rewrite (comm (length value)),assoc.
 assert (cancel:forall n x y,n+x=n+y -> x=y).
 { induction n;cbn;intros x y X;[assumption|apply IHn;now injection X]. }
 f_equal. apply (cancel (z-a)).
 rewrite (split_order _ _ (proj1 (le_bool _ _) Y)),assoc,(comm (z-a) a).
 now rewrite (split_order _ _ (proj1 (le_bool _ _) H)),(split_order _ _ (proj1 (le_bool _ _) H4)).
Qed.
Lemma undo old x next: physical old x=Some next->reversible old (Some x) next.
Proof.
 destruct x as [cap [|window prior live] tag];cbn [physical reversible destination rendered limit].
 - unfold insertAt. intro E. destruct (facts _ _ _ _ _ _ E) as [_ [B [L [T [M _]]]]].
   pose proof (slice _ _ _ _ _ _ E) as W. set (i:=PaddingProgram.initial old) in *.
   pose proof (@BlankOwner.zero_visual_delta cap (firstn i old) (skipn i old) tag old) as F.
   cbv zeta in F. rewrite take_drop,Reload.keep_length in F by now apply le_bool.
   rewrite <-W in F. exact (proj2 (proj2 (F L T M))).
 - intro E. intros prefix hidden rest U A Z H.
   unfold SemanticProgram.publish in E. cbn [SemanticProgram.from SemanticProgram.past] in E.
   destruct (facts _ _ _ _ _ _ E) as [_ [_ [L [T [M N]]]]].
   pose proof E as R. apply slice in R.
   assert (V:SemanticProgram.choose old (SemanticProgram.bound (low window) (endOf old window))
                 tag prior live=tag).
   { destruct H as [G|G].
     - unfold SemanticProgram.choose. cbn [SemanticProgram.from SemanticProgram.past].
       rewrite Z,A,G;cbn [length];now rewrite <-plus_n_O,never_self.
     - destruct (OwnerPath.sameOwner live prior) eqn:C.
       + apply OwnerReplay.same_owner_iff in C;tauto.
       + unfold SemanticProgram.choose. rewrite C.
         repeat match goal with |-context [andb ?p ?q]=>destruct p;cbn [andb] end;reflexivity. }
   rewrite V in R. rewrite Z,A,U,keep_prefix,<-length_app,(app_assoc prefix hidden rest),drop_prefix in R.
   rewrite A,U,R. rewrite R in T. rewrite Z,U in N. rewrite A,U in M. rewrite U in L.
   exact (proj2 (@StructuralIntent.command_write cap prefix hidden rest tag prior live H L T M N)).
Qed.
Definition replay old receipt next :=
 match receipt with
 | None=>true
 | Some x=>match physical old x with
    | Some value=>OwnerPath.equal value next | None=>false end end.
Definition consistent old receipt next :=
 match receipt with None=>True | Some x=>retained old x next /\ reversible old receipt next end.
Theorem delivered old receipt next:
 replay old receipt next=true->consistent old receipt next.
Proof.
 destruct receipt as [x|];[|exact (fun _=>I)]. cbn [replay consistent].
 destruct (physical old x) as [value|] eqn:E;[|discriminate].
 intro K. apply OwnerReplay.equal_iff in K;subst. split;[exact (exact old x next E)|now apply undo].
Qed.
