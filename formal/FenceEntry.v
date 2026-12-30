(* The paragraph read belongs to the OLD document. The visible split may
   have no receipt (format-only notification) or a one-unit receipt. Neither
   supplies the insertion point. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Native NativeEdit Rendering StringEditor
  DelimiterProgram MarkupProgram CommandProgram FencedCommand BlockClosure
  Automatic HistoryEntryProgram Rank Balance Restriction.
Record Observation := seen {
 attached:bool; current:bool; aligned:bool; validRow:bool; empty:bool; code:bool;
 intact:bool; separator:bool; found:bool; sameStart:bool; sameOld:bool;
 removedAny:bool; single:bool
}.
Definition guard split a :=
 andb (blankCurrent (attached a) (current a) (aligned a) (validRow a) (empty a) (code a))
      (blankReceipt split (intact a) (separator a) (found a) (sameStart a)
         (sameOld a) (removedAny a) (single a)).
Definition fresh a :=
 attached a=true /\ current a=true /\ aligned a=true /\
 validRow a=true /\ empty a=true /\ code a=true.
Definition oneBreak a :=
 found a=true /\ sameStart a=true /\ sameOld a=true /\ removedAny a=false /\ single a=true.
Definition allowed (split:bool) a :=
 fresh a /\ (if split then separator a=true /\ (intact a=true \/ oneBreak a) else intact a=true).

Lemma both_iff a b (P Q:Prop) : (a=true <-> P) -> (b=true <-> Q) -> andb a b=true <-> P /\ Q.
Proof. intros L R. pose proof (Damage.andb_iff a b). tauto. Qed.
Theorem projection_exact split a : guard split a=true <-> allowed split a.
Proof.
 unfold guard,allowed,fresh,oneBreak.
 apply both_iff.
 - unfold blankCurrent. destruct (attached a),(current a),(aligned a),
     (validRow a),(empty a),(code a);cbn;intuition discriminate.
 - unfold blankReceipt. destruct split;[|tauto].
   apply both_iff;[tauto|].
   destruct (intact a);[tauto|].
   destruct (found a),(sameStart a),(sameOld a),(removedAny a),(single a);
     cbn;intuition discriminate.
Qed.

(* There is no control-flow edge that may exchange empty and non-empty
   projections by testing the paragraph length after insertBlock. *)
Definition splitNeeded (line:Text) := negb (Nat.eqb (length line) 0).
Definition enter limit s low n left right frame marker label wave line old point obs :=
 let split:=splitNeeded line in
 if guard split obs then
   match blankCall limit s low n left right frame marker label wave with
   | None=>None
   | Some next=>Some (next,visibleAfter split old point)
   end
 else None.
Theorem rejects_stale limit s low n left right frame marker label wave line old point obs :
 ~allowed (splitNeeded line) obs ->
 enter limit s low n left right frame marker label wave line old point obs=None.
Proof.
 intro N. unfold enter. destruct (guard _ _) eqn:G;[|reflexivity].
 apply projection_exact in G. contradiction.
Qed.

Theorem before_any_payload (s pre line post marker label:Text) low n left right frame wave limit obs :
 let cut:=low+Nat.min (if frame:bool then 1 else left) n in
 let add:=blankIntent frame left right n marker label wave in
 let expected:=firstn cut s++add++skipn cut s in
 let prefix:=pre++line in
 let split:=splitNeeded line in
 let live:=prefix++post in
 let next:=prefix++(if split then LF::post else post) in
 low+n<=length s -> length s<=limit -> length s+length add<=limit ->
 Native.seam s cut=true -> allowed split obs ->
 enter limit s low n left right frame marker label wave line live (length prefix) obs=
   Some (expected,next) /\
 splice expected cut (length add) []=s /\
 (split=true -> splice next (length prefix) 1 []=live).
Proof.
 intros cut add expected prefix split live next E L A B H.
 pose proof (@blank_dispatch limit s low n left right frame marker label wave E L A B)
   as [_ [_ [W R]]].
 unfold enter. fold split. apply projection_exact in H. rewrite H,W.
 split.
 - unfold visibleAfter,live,next. destruct split;[|reflexivity].
   unfold splice. rewrite keep_prefix,<-plus_n_O,drop_prefix. reflexivity.
 - split;[exact R|]. intros S. unfold next,live. rewrite S.
   exact (write_exact prefix [LF] post []).
Qed.

Theorem typed_opener (pre line post:Text) :
 let ticks:Text:=96::96::[] in
 let at_:=length ((pre++line)++ticks) in
 let col:=length (line++ticks) in
 let edge:=fenceAtCaret false false true true in
 canConsume at_ at_ (length ticks) col true true true=true /\
 authorize (decide Double Backtick false edge false false false) false false=Fence /\
 splice ((pre++line)++ticks++post) (at_-length ticks) (length ticks) []=(pre++line)++post.
Proof.
 intros ticks at_ col edge.
 assert (C:canConsume at_ at_ (length ticks) col true true true=true).
 { apply receipt. repeat split;[apply le_n_S,le_0_n|].
   unfold col. rewrite length_app,comm. apply plus_left. }
 split;[exact C|]. split;[reflexivity|].
 exact (proj1 (consume_span pre line ticks post [] at_ true true true C)).
Qed.
Print Assumptions typed_opener.
Print Assumptions projection_exact.
Print Assumptions before_any_payload.

(* A temporary suffix can be removed only at a complete token boundary.
   Erasing the only glyph must not leave an empty pair of style delimiters. *)
Theorem suffix_is_bounded negative hasLeft a z prior n :
 acceptSuffix negative hasLeft a z prior n=true <->
 negative=false /\ a<z /\ z<=n /\
 (if hasLeft then prior<a else a=0 /\ z=n).
Proof.
 unfold acceptSuffix.
 assert (N:forall i j, Nat.leb i j=false <-> j<i).
 { induction i as [|i IH]; intros [|j]; simpl.
   - split; [discriminate|intros H; inversion H].
   - split; [discriminate|intros H; inversion H].
   - split; [intros;apply le_n_S,le_0_n|reflexivity].
   - split; [intro H;apply le_n_S,IH,H|intro H;apply IH,le_S_n,H]. }
 assert (F:forall i j, Nat.ltb i j=false <-> j<=i).
 { intros. split; [intro H;apply le_bool,less_true,H|intro H;apply less_false,le_bool,H]. }
 assert (E:forall i j, Nat.eqb i j=true <-> i=j).
 { intros. split; [apply eqb_true|intro H;rewrite H;apply self_equal]. }
 assert (A:forall x, negb x=true <-> x=false) by (destruct x;split;intros;try discriminate;reflexivity).
 assert (B:forall x, negb x=false <-> x=true) by (destruct x;split;intros;try discriminate;reflexivity).
 assert (O:forall x y, orb x y=false <-> x=false /\ y=false)
   by (destruct x,y;intuition discriminate).
 split.
 - intro H. apply A in H. apply O in H as [H R].
   apply O in H as [H L]. apply O in H as [H Z]. apply O in H as [H X].
   apply N in X. apply F in Z. repeat split;try assumption.
   destruct hasLeft.
   + apply N,L.
   + cbn [andb negb] in R. apply O in R as [U V]. split;apply E,B;assumption.
 - intros [H [X [Z J]]]. apply A,O. split.
   + apply O. split.
     * apply O. split;[apply O;split;[exact H|apply N,X]|apply F,Z].
     * destruct hasLeft;[apply N,J|reflexivity].
   + destruct hasLeft;[reflexivity|]. cbn [andb negb]. destruct J as [U V].
     apply O. split;apply B,E;assumption.
Qed.
Print Assumptions suffix_is_bounded.
