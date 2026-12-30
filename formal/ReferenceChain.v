(* One physical line break belongs to exactly one joined group. The
   transient projection can still have every physical row: suppressing
   only its first join must not make a later suffix collapse on its own. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank
  Restriction Selection Balance Bridge ReferenceProgram.
Set Implicit Arguments.

Definition openEdge row := edge row true false false false false.
Definition plain (i:nat) := i.
Definition afterRow lf (row:Text) := lf+1+length row.
Definition spelling rows := flat_map (fun row:Text=>LF::row) rows.
Definition ends lf rows := lf+length (spelling rows).
Lemma plusOne n : n+1=S n.
Proof. now rewrite <-plus_n_Sm,<-plus_n_O. Qed.
Lemma append_row lf r more :
  ends lf (r::more)=ends (afterRow lf r) more.
Proof.
  unfold ends,afterRow,spelling. cbn [flat_map].
  rewrite length_app. cbn [length]. now rewrite plusOne,!assoc,<-plus_n_Sm.
Qed.
Lemma to_right lf r : lf<afterRow lf r.
Proof. unfold afterRow. rewrite plusOne. apply plus_left. Qed.
Lemma later lf rs : lf<=ends lf rs.
Proof. apply plus_left. Qed.
Lemma forward lf r rest : lf<ends lf (r::rest).
Proof. rewrite append_row. exact (trans (to_right lf r) (later _ _)). Qed.

(* While a run is still open, every step writes the very same key. This
   equation is pointwise so no axiom of function extensionality is needed. *)
Theorem same_key rows : forall m head lf point,
  link (put m head lf) (Some head) lf (map openEdge rows) point =
     put m head (ends lf rows) point.
Proof.
  induction rows as [|r rows IH];intros m head lf point.
  - unfold ends,spelling. cbn [flat_map length]. now rewrite <-plus_n_O.
  - change (link (put (put m head lf) head (afterRow lf r))
                (Some head) (afterRow lf r) (map openEdge rows) point =
            put m head (ends lf (r::rows)) point).
    rewrite IH,append_row. unfold put. now destruct (Nat.eqb point head).
Qed.
Lemma group_index lf r rest point :
  link plain None lf (map openEdge (r::rest)) point =
    put plain lf (ends lf (r::rest)) point.
Proof.
  rewrite append_row. exact (same_key rest plain lf (afterRow lf r) point).
Qed.
Theorem no_suffix lf r rest point :
  lf<>point -> link plain None lf (map openEdge (r::rest)) point=point.
Proof.
  intro N. rewrite group_index. unfold put.
  destruct (Nat.eqb point lf) eqn:E;[apply eqb_true in E;congruence|reflexivity].
Qed.
Theorem held_or_ready lf r rest suffix :
  let last:=ends lf (r::rest) in
  let sourceEnd:=last+suffix in
  let ranges:=link plain None lf (map openEdge (r::rest)) in
  extend ranges sourceEnd lf false false true=lf /\
  extend ranges sourceEnd lf false false false=last /\
  (forall point,lf<point -> forall flag,extend ranges sourceEnd point false false flag=point).
Proof.
  intros last sourceEnd ranges. split;[reflexivity|]. split.
  - unfold extend,ranges. rewrite group_index. unfold put. rewrite self_equal.
    change ((if andb (Nat.ltb lf last) (Nat.leb last (last+suffix)) then last else lf)=last).
    unfold Nat.ltb,last. now rewrite (proj1 (le_bool _ _) (forward lf r rest)),le_plus.
  - intros point H flag. unfold extend,ranges. rewrite no_suffix.
    + rewrite never_self. now destruct flag.
    + intro E. subst point. exact (no_cycle H).
Qed.

(* A barrier also protects a finished group from all future hash
   updates, regardless of corruption or the sizes of following rows. *)
Lemma behind edges : forall m head lf point,
  point<lf -> (match head with None=>True | Some k=>point<k end) ->
  link m head lf edges point=m point.
Proof.
  induction edges as [|e tail IH];intros m head lf p H K;[reflexivity|].
  cbn [link]. pose proof (trans H (le_S_n _ _ (le_S _ _ (to_right lf (nextRow e))))) as L.
  destruct (connects e).
  - set (a:=match head with None=>lf | Some k=>k end).
    assert (A:p<a) by (unfold a;destruct head;assumption).
    rewrite IH;[|exact L|exact A]. unfold put.
    destruct (Nat.eqb p a) eqn:B;[apply eqb_true in B;subst;exact (False_rect _ (no_cycle A))|reflexivity].
  - now rewrite IH.
Qed.
Theorem boundary m head lf e tail p :
  connects e=false -> p<=lf -> link m head lf (e::tail) p=m p.
Proof.
  intros B P. cbn [link]. rewrite B. apply behind;[|exact I].
  exact (trans (le_n_S _ _ P) (to_right lf (nextRow e))).
Qed.
Theorem hidden_barrier data a b c d :
  connects (edge data a true b c d)=false /\
  connects (edge data a b true c d)=false /\
  connects (edge data a b c true d)=false /\
  connects (edge data a b c d true)=false.
Proof. now destruct a,b,c,d. Qed.
Print Assumptions same_key.
Print Assumptions held_or_ready.
Print Assumptions boundary.
Print Assumptions hidden_barrier.

(* The inline observer and block reader can see the same MD_TEXT_CODE
   bytes. A code block's own paragraph breaks must remain addressable
   when a different marker elsewhere in the source changes its role. *)
Require Import InlineProgram.
Theorem payload_bound m head lf row hiddenL hiddenR blankL blankR sameBlock emitted opaque tail p :
  let join:=joinedBreak true false (syntaxBreak sameBlock emitted opaque) in
  let e:=edge row join hiddenL hiddenR blankL blankR in
  p<=lf -> link m head lf (e::tail) p=m p.
Proof. intros join e P. apply boundary;[unfold e,join; now destruct sameBlock,emitted,opaque|exact P]. Qed.
Theorem span_break code sameBlock emitted opaque :
  joinedBreak code true (syntaxBreak sameBlock emitted opaque)=
  syntaxBreak sameBlock emitted opaque.
Proof. now destruct code,sameBlock,emitted,opaque. Qed.
Print Assumptions payload_bound.
Print Assumptions span_break.
