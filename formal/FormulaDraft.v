(* A formula draft owns the interval captured at open time. Positions
   are relative to the live editing string, not to a mutable Qt cursor.
   No equality test on text can revive an invalidated owner. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Operations Rendering StringEditor NativeEdit
  Selection Restriction Rank Balance Bridge Damage DraftProgram DraftMove.
Set Implicit Arguments.
Definition range (l x:Text) := interval (length l) (length l+length x).
Definition owns (t:Interval) (s x:Text) :=
  exists l r, s=l++x++r /\ t=range l x.
Definition grant t (v s:Text) :=
  splice s (first t) (limit t-first t) v.
Theorem granted l x r v : grant (range l x) v (l++x++r)=l++v++r.
Proof.
  unfold grant,range. cbn [first limit]. rewrite sub_plus,write_exact. reflexivity.
Qed.
Lemma or_true a b : orb a b=true <-> (a=true \/ b=true).
Proof. destruct a,b;cbn;intuition discriminate. Qed.
Lemma earlier_exact a z p n :
  earlier a z p (p+n)=true <-> p+n<=a /\ (p<a \/ a<z).
Proof.
  unfold earlier. split.
  - intro H. apply Damage.andb_iff in H as [L R]. apply or_true in R.
    split;[now apply le_bool|]. destruct R as [E|E];[left|right];now apply le_bool.
  - intros [L R]. apply Damage.andb_iff. split;[now apply le_bool|].
    apply or_true. destruct R as [E|E];[left|right];now apply le_bool.
Qed.
Lemma later_exact a z p : later a z p=true <-> z<=p /\ (z<p \/ a<z).
Proof.
  unfold later. split.
  - intro H. apply Damage.andb_iff in H as [L R]. apply or_true in R.
    split;[now apply le_bool|]. destruct R as [E|E];[left|right];now apply le_bool.
  - intros [L R]. apply Damage.andb_iff. split;[now apply le_bool|].
    apply or_true. destruct R as [E|E];[left|right];now apply le_bool.
Qed.

Theorem retained t p n k : (exists u, follow t p n k=Some u) <->
  (p+n<=first t /\ (p<first t \/ first t<limit t)) \/
  (limit t<=p /\ (limit t<p \/ first t<limit t)).
Proof.
  unfold follow. split.
  - intros [u H]. destruct (earlier _ _ _ _) eqn:A;[left;now apply earlier_exact|].
    destruct (later _ _ _) eqn:B;[right;now apply later_exact|discriminate].
  - intros [A|B].
    + apply earlier_exact in A. rewrite A. eexists;reflexivity.
    + apply later_exact in B. rewrite B. destruct (earlier _ _ _ _);eexists;reflexivity.
Qed.

(* Express a disjoint notification as an actual splice. A typed delimiter
   outside the draft can be arbitrarily long or completely malformed. *)
Lemma shifted_length (l old r v:Text) :
  length ((l:Text)++old++r)-length old+length v=length (l++v++r).
Proof.
  rewrite !length_app,(comm (length old) (length r)),assoc,<-assoc.
  rewrite (assoc (length l) (length r)),cancel_end,<-assoc,(comm (length r)). reflexivity.
Qed.

Lemma before_owner (l old middle x r v:Text) u :
  let p:=length l in let n:=length old in
  let t:=range (l++old++middle) x in
  follow t p n (length v)=Some u ->
  u=range (l++v++middle) x /\
  forall text, grant u text (splice (l++old++middle++x++r) p n v)=
     l++v++middle++text++r.
Proof.
  intros p n t E.
  assert (Le:p+n<=first t).
  { unfold p,n,t,range. cbn [first]. rewrite !length_app,assoc. apply plus_left. }
  unfold follow in E.
  destruct (earlier _ _ _ _) eqn:H.
  - injection E as E. subst u. unfold t,range. cbn [limit first].
    rewrite shifted_length.
    replace (length (l++old++middle)+length x-n+length v)
       with (length (l++v++middle)+length x).
    + split;[reflexivity|]. intro text. unfold p,n. rewrite write_exact.
      rewrite (app_assoc v middle),(app_assoc l (v++middle)).
      change (grant (range (l++v++middle) x) text ((l++v++middle)++x++r)=l++v++middle++text++r).
      rewrite granted. now rewrite <-!app_assoc.
    + unfold n. rewrite <- (length_app (l++old++middle) x),
        <- (length_app (l++v++middle) x),<- !app_assoc,shifted_length. reflexivity.
  - destruct (later _ _ _) eqn:R;[|discriminate].
    apply later_exact in R as [G [K|K]].
    + exfalso. apply (no_cycle (trans K (trans (plus_left p n) (trans Le (plus_left _ _))))).
    + exfalso. apply (no_cycle (trans K (trans G (trans (plus_left p n) Le)))).
Qed.
Theorem after_owner (l x middle old r v:Text) :
  let t:=range l x in let p:=length (l++x++middle) in
  follow t p (length old) (length v)=Some t ->
  forall text, grant t text (splice ((l++x++middle)++old++r) p (length old) v)=
    l++text++middle++v++r.
Proof.
  intros t p _ text. unfold p,t. rewrite write_exact,<- !app_assoc. apply granted.
Qed.

Lemma take_left (l r:Text) p :
  p<=length l -> firstn p (l++r)=firstn p l.
Proof.
  revert p. induction l;intros [|p] H;try solve [reflexivity|inversion H].
  cbn [app firstn]. f_equal. exact (IHl _ (le_S_n _ _ H)).
Qed.
Lemma drop_left (l r:Text) p :
  p<=length l -> skipn p (l++r)=skipn p l++r.
Proof.
  revert p. induction l;intros [|p] H;try solve [reflexivity|inversion H].
  exact (IHl _ (le_S_n _ _ H)).
Qed.
Lemma split_left (l r:Text) p n v :
  p+n<=length l -> splice (l++r) p n v=splice l p n v++r.
Proof.
  intro H. unfold splice. rewrite take_left by exact (trans (plus_left _ _) H).
  rewrite drop_left by exact H. now rewrite <-!app_assoc.
Qed.
Lemma split_right (l r:Text) i n v :
  splice (l++r) (length l+i) n v=l++splice r i n v.
Proof.
  induction l as [|x l IH];[reflexivity|].
  change (x::splice (l++r) (length l+i) n v=x::(l++splice r i n v)).
  now rewrite IH.
Qed.
Require Import Reload InputStream.
Lemma result_length l p n v : p+n<=length l ->
  length (splice l p n v)=length l-n+length v.
Proof.
  intro H. unfold splice. rewrite !length_app.
  assert (T:length (firstn p l)=p).
  { apply Reload.keep_length,le_bool; exact (trans (plus_left _ _) H). }
  rewrite T,InputStream.tail_length,(comm (length v)),assoc.
  pose proof (f_equal (fun z=>z-n) (split_order _ _ (proj1 (le_bool _ _) H))) as E.
  cbn beta in E. rewrite (comm p n),<-assoc,sub_plus in E. rewrite (comm n p) in E.
  now rewrite E.
Qed.
Theorem preserves_owner t s x :
  owns t s x -> forall p n v u,
  follow t p n (length v)=Some u -> owns u (splice s p n v) x.
Proof.
  intros [l [r [-> ->]]] p n v u.
  unfold follow,range. cbn [first limit].
  destruct (earlier _ _ _ _) eqn:A.
  - intro Q. injection Q as Q. subst u. apply earlier_exact in A as [L _].
    exists (splice l p n v),r. split;[now apply split_left|].
    unfold range. rewrite result_length by exact L. f_equal.
    assert (B:n<=length l) by (rewrite comm in L;exact (trans (plus_left _ _) L)).
    pose proof (split_order _ _ (proj1 (le_bool _ _) B)) as E.
    replace (length l + length x - n) with (length l - n + length x).
    + now rewrite <-!assoc,(comm (length x)).
    + clear L. rewrite <-E,<-assoc, !sub_plus. reflexivity.
  - destruct (later _ _ _) eqn:B;[|discriminate].
    intro Q. injection Q as Q. subst u. apply later_exact in B as [R _].
    rewrite <-length_app in R.
    pose proof (split_order _ _ (proj1 (le_bool _ _) R)) as E.
    exists l, (splice r (p-length (l++x)) n v). split;[|reflexivity].
    rewrite (app_assoc l x),<- E,split_right. now rewrite <-app_assoc,sub_plus.
Qed.
Print Assumptions preserves_owner.

Record Notice := notification { pos:nat; removed:nat; value:Text }.
Definition dispatch issued edit :=
  match issued with
  | Some t=>follow t (pos edit) (removed edit) (length (value edit))
  | None=>None
  end.
Fixpoint through events owner :=
  match events with []=>owner | e::rest=>through rest (dispatch owner e) end.
Fixpoint materialize events (s:Text) :=
  match events with
  | []=>s | e::rest=>materialize rest (splice s (pos e) (removed e) (value e))
  end.
Lemma stale events : through events None=None.
Proof. induction events;[reflexivity|exact IHevents]. Qed.
Theorem survives events : forall t s x u,
  owns t s x -> through events (Some t)=Some u ->
  owns u (materialize events s) x.
Proof.
  induction events as [|e rest IH];intros t s x u O Q.
  - injection Q as Q. now subst u.
  - cbn [through dispatch] in Q.
    destruct (follow _ _ _ _) as [m|] eqn:F.
    + eapply IH;[exact (@preserves_owner t s x O _ _ _ _ F)|exact Q].
    + rewrite stale in Q. discriminate.
Qed.
Theorem successful_write events t s x u new :
  owns t s x -> through events (Some t)=Some u ->
  exists l r, materialize events s=l++x++r /\ u=range l x /\
    grant u new (materialize events s)=l++new++r.
Proof.
  intros O T. destruct (@survives events t s x u O T) as [l [r [A B]]].
  exists l,r. split;[exact A|split;[exact B|]]. rewrite A,B;apply granted.
Qed.
Theorem lost_once t p n v actions :
  follow t p n (length v)=None -> through (notification p n v::actions) (Some t)=None.
Proof.
  intro F. cbn [through dispatch pos removed value]. rewrite F. apply stale.
Qed.
Theorem not_lost_before (t:Interval) p n k :
  p+n<=first t -> p<first t ->
  follow t p n k=Some (interval (first t-n+k) (limit t-n+k)).
Proof.
  intros L R. unfold follow.
  rewrite (proj2 (earlier_exact _ _ _ _) (conj L (or_introl R))). reflexivity.
Qed.
Theorem not_lost_after (t:Interval) p n k :
  first t<=limit t -> limit t<p -> follow t p n k=Some t.
Proof.
  intros L R. unfold follow.
  destruct (earlier _ _ _ _) eqn:A.
  - apply earlier_exact in A as [B _]. exfalso.
    exact (no_cycle (trans R (trans (plus_left _ n) (trans B L)))).
  - rewrite (proj2 (later_exact _ _ _) (conj (le_S_n _ _ (le_S _ _ R)) (or_introl R))).
    reflexivity.
Qed.
Print Assumptions successful_write.
Print Assumptions lost_once.
Print Assumptions not_lost_before.
Print Assumptions not_lost_after.

(* The key closing the draft is external. For a display formula a
   single trailing dollar already lives in the draft, never the source.
   Strip it only from the submitted copy. *)
Definition candidate (draft:Text) paired :=
  if paired:bool then firstn (length draft-1) draft else draft.
Definition finish live bound available writable active draft paired :=
  if authorized live bound available writable active
  then (Some (candidate draft paired), draft) else (None,draft).
Theorem issue live bound available writable active draft paired :
  let result:=finish live bound available writable active draft paired in
  snd result=draft /\
  (fst result=Some (candidate draft paired) <->
   live=true /\ bound=true /\ available=true /\ writable=true /\ active=true).
Proof. destruct live,bound,available,writable,active;cbn;intuition discriminate. Qed.
Theorem exact_display text :
  finish true true true true true (text++[36]) true=(Some text,text++[36]).
Proof.
  unfold finish,candidate. rewrite length_app,cancel_end,keep_prefix. reflexivity.
Qed.
Theorem can_close opener locked selected atEnd paired tailDollar escaped :
  closeDraft opener locked selected atEnd paired tailDollar escaped=true <->
  opener=true /\ locked=false /\ selected=false /\ atEnd=true /\
  (paired=false \/ tailDollar=true) /\ escaped=false.
Proof. destruct opener,locked,selected,atEnd,paired,tailDollar,escaped;cbn;intuition discriminate. Qed.
Theorem accepts_formula writable body available protected inlineCode complex :
  allowNew writable body available protected inlineCode complex=true <->
   writable=true /\ body=true /\ available=true /\ protected=false /\
   inlineCode=false /\ complex=false.
Proof. destruct writable,body,available,protected,inlineCode,complex;cbn;intuition discriminate. Qed.
Print Assumptions issue.
Print Assumptions exact_display.
Print Assumptions can_close.
Print Assumptions accepts_formula.

Theorem dollar_is_data rows opener locked selected atEnd paired tail escaped :
 opener=false \/ draftDepth rows 0<>0 ->
 closes rows opener locked selected atEnd paired tail escaped=false.
Proof.
 intros [->|H];[reflexivity|]. unfold closes.
 destruct (draftDepth rows 0);[contradiction|]. now destruct (closeDraft _ _ _ _ _ _ _).
Qed.
Print Assumptions dollar_is_data.
