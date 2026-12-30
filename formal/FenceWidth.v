(* The actual writer is a left fold over visible code lines. The
   independent specification computes its minimum from the right.
   Measure requirements in excess of the three mandatory units. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Rendering NativeEdit Rank Balance Bridge
               FenceProgram FenceLexer Paste Paths.
Set Implicit Arguments.
Theorem checked_row limit s :
  length s<limit -> checkedFence limit s=boundary (rowText s).
Proof.
  intro H. unfold checkedFence. destruct (Nat.leb limit (length s)) eqn:L.
  - apply le_bool in L. exfalso. exact (no_cycle (trans H L)).
  - apply physical_read.
Qed.
Lemma strict_invert i j : Nat.leb (S j) i=negb (Nat.leb i j).
Proof.
  revert j. induction i;intros [|j];try reflexivity. exact (IHi j).
Qed.
Lemma width_once wave width row :
  enclosingWidth wave (3+width) (boundary row) =
  3 + longestCloser (requiredWidth wave row) width.
Proof.
  unfold requiredWidth. destruct (boundary row) as [[t m b]|];[|reflexivity].
  unfold enclosingWidth,Kernel.closes. cbn [bare tilde extra].
  destruct b;[|reflexivity]. destruct (if wave then t else negb t);[|reflexivity].
  unfold longestCloser. cbn [andb]. rewrite strict_invert.
  change ((if Nat.leb width m then S (3+m) else 3+width) =
          3+(if negb (Nat.leb width m) then width else S m)).
  now destruct (Nat.leb width m).
Qed.
Lemma join a b : longestCloser a b=Nat.max a b.
Proof.
  unfold longestCloser. destruct (Nat.leb a b) eqn:L; symmetry.
  - apply max_forward. now apply le_bool.
  - apply max_reverse. apply le_bool. now apply swap_order.
Qed.
Lemma commute a b : longestCloser a b=longestCloser b a.
Proof. rewrite !join. apply max_comm. Qed.
Lemma independent a b c : longestCloser a (longestCloser b c) =
                            longestCloser b (longestCloser a c).
Proof.
  rewrite !join. revert b c. induction a;intros [|b] [|c];try reflexivity;
    cbn [Nat.max]; [now rewrite max_comm|now rewrite IHa].
Qed.
Lemma through_rows wave rows a b :
  widthFor wave (longestCloser a b) rows=longestCloser a (widthFor wave b rows).
Proof. induction rows;[reflexivity|]. cbn [widthFor]. now rewrite IHrows,independent. Qed.
Fixpoint enclose wave current rows :=
  match rows with
  | []=>current
  | x::xs=>enclose wave (enclosingWidth wave current (boundary x)) xs
  end.
Theorem native_minimum wave rows : forall m,
  enclose wave (3+m) rows = 3+widthFor wave m rows.
Proof.
  induction rows as [|x xs IH]; intro m;[reflexivity|].
  cbn [widthFor enclose]. now rewrite width_once,IH,through_rows.
Qed.

Lemma concat wave l r : forall k, enclose wave k (l++r)=enclose wave (enclose wave k l) r.
Proof. induction l;intros;[reflexivity|]. cbn [app enclose]. apply IHl. Qed.
Lemma unchanged wave m old :
  ahead boundary (mark wave m true) old=false -> forall newWidth, m<=newWidth ->
  enclose wave (3+newWidth) old=3+newWidth.
Proof.
  induction old as [|x xs IH];[reflexivity|].
  cbn [ahead]. unfold closesLine. destruct (boundary x) as [marker|] eqn:X.
  - intro H. destruct (EditRender.closes _ _) eqn:C;[discriminate|].
    intros n N. cbn [enclose]. rewrite X. unfold enclosingWidth.
    assert (E:nativeCloses (mark wave n true) marker=false).
    { rewrite close_exact. unfold EditRender.closes in C|-*. cbn [extra tilde] in *.
      destruct (bare marker), (if wave then tilde marker else negb (tilde marker));try reflexivity.
      cbn [andb] in C|-*. destruct (Nat.leb n (extra marker)) eqn:L;[|reflexivity].
      rewrite (leb_chain _ _ _ (proj1 (le_bool _ _) N) L) in C. discriminate. }
    unfold nativeCloses in E. cbn [tilde extra] in E. rewrite E. now apply IH.
  - intro H. intros n N. cbn [enclose]. rewrite X. now apply IH.
Qed.
Lemma increase wave xs m : m<=widthFor wave m xs.
Proof.
  induction xs as [|x xs IH];[constructor|]. cbn [widthFor]. unfold longestCloser.
  destruct (Nat.leb _ _) eqn:E;[assumption|]. apply swap_order,le_bool in E.
  exact (trans IH E).
Qed.
(* After a local splice it suffices to inspect NEW physical lines at
   the join. The unchanged prefix and suffix cannot demand a wider
   marker. No hypothesis at all about the new payload's syntax. *)
Theorem inspect_only_changed wave oldWidth l old r inserted :
  let m:=mark wave oldWidth true in
  ahead boundary m (l++old++r)=false ->
  enclose wave (3+oldWidth) (l++inserted++r) =
  enclose wave (3+oldWidth) inserted.
Proof.
  cbn zeta. intro H.
  assert (A:forall xs ys, ahead boundary (mark wave oldWidth true) (xs++ys)=
    orb (ahead boundary (mark wave oldWidth true) xs) (ahead boundary (mark wave oldWidth true) ys)).
  { induction xs;intros ys;[reflexivity|]. cbn [app ahead]. rewrite IHxs.
    now destruct (closesLine _ _ _). }
  rewrite !A in H.
  destruct (ahead _ _ l) eqn:L,(ahead _ _ old),(ahead _ _ r) eqn:R;try discriminate.
  rewrite !concat,(@unchanged wave oldWidth l L oldWidth (le_n _)).
  rewrite native_minimum. apply unchanged with (m:=oldWidth);[assumption|apply increase].
Qed.
Print Assumptions native_minimum.
Print Assumptions inspect_only_changed.

(* A language edit can make a formerly non-bare opener bare. The same
   closing delimiter still follows it, so every earlier lookahead has
   the same answer even in a malformed prefix. This argument needs no
   agreement about orphaned syntax elsewhere in the document. *)
Lemma dominates m t openLine endLine :
  boundary openLine=Some t -> closesLine boundary t endLine=true ->
  closesLine boundary m openLine=true -> closesLine boundary m endLine=true.
Proof.
  unfold closesLine. intros O. rewrite O. destruct (boundary endLine) as [u|];[|discriminate].
  destruct m as [a i b],t as [c j d],u as [k n f].
  unfold EditRender.closes. cbn [tilde extra bare].
  destruct a,c,k,d,f;cbn [andb negb];try discriminate;intros L R;exact (leb_chain _ _ _ R L).
Qed.
Lemma lookahead_tail m xs ys :
  ahead boundary m (xs++ys)=orb (ahead boundary m xs) (ahead boundary m ys).
Proof.
  induction xs as [|x xs IH];[reflexivity|].
  cbn [app ahead]. now rewrite IH;destruct (closesLine _ _ _).
Qed.
Lemma opening_shadowed m t op payload term rest :
  boundary op=Some t -> closesLine boundary t term=true ->
  ahead boundary m (op::payload++term::rest)=ahead boundary m (payload++term::rest).
Proof.
  intros O C. cbn [ahead]. destruct (closesLine boundary m op) eqn:H;[|reflexivity].
  rewrite lookahead_tail. cbn [ahead]. rewrite (@dominates m t op term O C H).
  now destruct (ahead _ _ _).
Qed.
Lemma equal_prefix broken old new :
  (forall m,ahead boundary m old=ahead boundary m new) ->
  forall pre state, Unchanged broken state pre old new.
Proof.
  intros H pre. induction pre as [|x xs IH];intro st;[constructor|].
  constructor;[|apply IH]. unfold step.
  destruct st as [m|];[reflexivity|]. destruct (boundary x);[|reflexivity].
  now rewrite !lookahead_tail,H.
Qed.
Theorem header_context broken pre op old tokenRow fresh payload term rest :
  boundary op=Some old -> boundary tokenRow=Some fresh ->
  closesLine boundary old term=true -> closesLine boundary fresh term=true ->
  ahead boundary old payload=false -> ahead boundary fresh payload=false ->
  let suffix:=payload++term::rest in
  outgoingSyntax broken None pre (op::suffix)=None ->
  let context:=leading broken None pre (op::suffix) in
  let tail:=map (fun x=>row x Code) payload++
            row term Closing::scan boundary broken None rest in
  scan boundary broken None (pre++op::suffix)=context++row op Opening::tail /\
  scan boundary broken None (pre++tokenRow::suffix)=context++row tokenRow Opening::tail.
Proof.
  intros O F C D A B suffix Idle context tail.
  assert (U:Unchanged broken None pre (op::suffix) (tokenRow::suffix)).
  { apply equal_prefix. intro m. unfold suffix.
    now rewrite (@opening_shadowed m old op payload term rest O C),
            (@opening_shadowed m fresh tokenRow payload term rest F D). }
  destruct (prefix_safe U) as [L E].
  rewrite (decompose broken None pre (op::suffix)),(decompose broken None pre (tokenRow::suffix)),
          <-L,<-E,Idle.
  unfold suffix. rewrite (@paste_closes_from_opener broken op term old payload rest O C A),
    (@paste_closes_from_opener broken tokenRow term fresh payload rest F D B).
  now split.
Qed.
Print Assumptions header_context.
(* Finishing a rich edit forgets the old width. The fold starts at
   exactly three, even for an originally longer, asymmetric pair. *)
Theorem least_safe_payload wave xs m :
  ahead boundary (mark wave m true) xs=false <->
  Nat.leb (widthFor wave 0 xs) m=true.
Proof.
  split;[|exact (selected_width_safe wave 0 xs m)].
  intro H.
  pose proof (@unchanged wave m xs H m (le_n m)) as E.
  rewrite native_minimum in E. injection E as E.
  assert (I:longestCloser m 0=m) by (rewrite commute;reflexivity).
  pose proof (through_rows wave xs m 0) as Z. rewrite I, E, commute in Z.
  unfold longestCloser in Z.
  destruct (Nat.leb (widthFor wave 0 xs) m) eqn:C;[reflexivity|].
  rewrite <-Z,leb_refl in C. discriminate.
Qed.
Theorem finish_minimal wave xs m n :
  ahead boundary (mark wave m true) xs=false ->
  Nat.leb m n=true ->
  let k := widthFor wave 0 xs in
  enclose wave 3 xs=3+k /\
  Nat.leb k m=true /\ Nat.leb k n=true /\
  ahead boundary (mark wave k true) xs=false /\
  (forall smaller, Nat.ltb smaller k=true ->
     ahead boundary (mark wave smaller true) xs=true).
Proof.
  intros H L k. apply least_safe_payload in H.
  split;[exact (native_minimum wave xs 0)|].
  split;[exact H|]. split;[exact (leb_chain _ _ _ H L)|].
  split;[apply arbitrary_code_paste|].
  intros smaller LT. destruct (ahead _ _ _) eqn:A;[reflexivity|].
  apply least_safe_payload in A. unfold Nat.ltb,k in LT.
  rewrite strict_invert,A in LT. discriminate.
Qed.
Print Assumptions finish_minimal.
