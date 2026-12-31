(* Each changed interval is emitted once, in post-edit coordinates.
   These statements cover any number of differences in a retained wing,
   including repeated letters, soft breaks and object replacement units. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor NativeEdit Rank Balance
 RefHistory DeliveryProgram.
Import DeliveryProgram.
Set Implicit Arguments.

Fixpoint values (spans:list Segment) : Text :=
 match spans with
 | []=>[]
 | Keep x::more=>x::values more
 | Replace s::more=>s++values more end.
Fixpoint owners (spans:list Segment) : list (option nat) :=
 match spans with
 | []=>[]
 | Keep x::more=>Some x::owners more
 | Replace s::more=>map (fun _=>None) s++owners more end.
Fixpoint byPosition (old now:Text) : list (option nat) :=
 match old,now with
 | x::xs,y::ys=>(if Nat.eqb x y then Some x else None)::byPosition xs ys
 | _,_=>[] end.
Lemma extend_exact y s :
 values (extend y s)=y::values s /\ owners (extend y s)=None::owners s.
Proof. destruct s as [|[x|p] s];now split. Qed.
Theorem exact_segments old now : length old=length now ->
 values (changes old now)=now /\ owners (changes old now)=byPosition old now.
Proof.
 revert now. induction old as [|x t IH];intros [|y u] E;try discriminate;[now split|].
 injection E as E. destruct (IH u E) as [D P].
 cbn [changes byPosition]. destruct (Nat.eqb x y) eqn:H.
 - apply eqb_true in H. subst y. cbn [values owners]. now rewrite D,P.
 - rewrite (proj1 (extend_exact _ _)),(proj2 (extend_exact _ _)),D,P. now split.
Qed.

Fixpoint applyIntervals (doc:Text) at_ (s:list Segment) :=
 match s with
 | []=>doc
 | Keep _::rest=>applyIntervals doc (S at_) rest
 | Replace data::rest=>applyIntervals (splice doc at_ (length data) data) (at_+length data) rest end.
Lemma skip_offset (p t:Text) n : skipn (length p+n) (p++t)=skipn n t.
Proof. induction p;cbn;auto. Qed.
Lemma extend_cut prefix old fresh tail parts :
 applyIntervals (prefix++old::tail) (length prefix) (extend fresh parts)=
 applyIntervals (prefix++fresh::tail) (S (length prefix)) parts.
Proof.
 assert (W:splice (prefix++old::tail) (length prefix) 1 [fresh]=prefix++fresh::tail).
 { exact (write_exact prefix [old] tail [fresh]). }
 destruct parts as [|[x|data] rest].
 - exact W.
 - cbn [applyIntervals extend length]. rewrite W,(comm (length prefix) 1). reflexivity.
 - cbn [applyIntervals extend length]. rewrite <-plus_n_Sm.
   unfold splice. rewrite keep_prefix,skip_offset.
   assert (P:firstn (S (length prefix)) (prefix++fresh::tail)=prefix++[fresh]).
   { clear W. induction prefix;cbn;[reflexivity|]. f_equal. now apply IHprefix. }
   rewrite P,<-app_assoc. cbn [app].
   replace (S (length prefix)+length data) with (length prefix+S (length data)) by (now rewrite <-plus_n_Sm).
   rewrite skip_offset. now rewrite <-plus_n_Sm.
Qed.
Theorem apply_exact old now : length old=length now -> forall prefix suffix,
 applyIntervals (prefix++old++suffix) (length prefix) (changes old now)=prefix++now++suffix.
Proof.
 revert now. induction old as [|x xs IH];intros [|y ys] H pre post;try discriminate;[reflexivity|].
 injection H as H. specialize (IH ys H (pre++[y]) post).
 rewrite length_app,<-!app_assoc in IH. cbn [length app] in IH.
 rewrite (comm (length pre) 1) in IH. cbn [Nat.add] in IH.
 cbn [changes app]. destruct (Nat.eqb x y) eqn:E.
 - apply eqb_true in E. subst. exact IH.
 - rewrite extend_cut. exact IH.
Qed.
Lemma none_when_same x : owners (changes x x)=map (@Some nat) x.
Proof.
 rewrite (proj2 (exact_segments x x eq_refl)). induction x;[reflexivity|].
 cbn [byPosition map]. now rewrite self_equal,IHx.
Qed.
Print Assumptions exact_segments.
Print Assumptions apply_exact.

(* Use only positional windows. Even if both discarded edges changed,
   neither is granted to the central edit and neither is lost. *)
Definition observe (before after live:Text) oldAt newAt width :=
 applyIntervals live newAt (changes (selected before oldAt width) (selected after newAt width)).
Definition reconcile (old fresh:Text) pos l n k r :=
 let i:=pos+l in
 let next:=splice old i n (selected fresh i k) in
 let left:=observe old fresh next pos pos l in
 observe old fresh left (i+n) (i+k) r.

Lemma at_left (p l center r t:Text) :
 selected (p++l++center++r++t) (length p) (length l)=l.
Proof. apply copy_exact. Qed.
Lemma at_middle (p l center r t:Text) :
 selected (p++l++center++r++t) (length p+length l) (length center)=center.
Proof. rewrite (app_assoc p l),<-length_app. apply copy_exact. Qed.
Lemma at_right (p l center r t:Text) :
 selected (p++l++center++r++t) (length p+length l+length center) (length r)=r.
Proof. rewrite (app_assoc p l),(app_assoc (p++l) center),<-!length_app. apply copy_exact. Qed.
Theorem all_three pre l a r post x b y :
 length l=length x -> length r=length y ->
 let original:=pre++l++a++r++post in
 let fresh:=pre++x++b++y++post in
 reconcile original fresh (length pre) (length l) (length a) (length b) (length r)=fresh.
Proof.
 intros L R old fresh. unfold reconcile,observe. cbv zeta.
 assert (V:selected fresh (length pre+length l) (length b)=b)
   by (rewrite L;apply at_middle).
 assert (P:selected fresh (length pre) (length l)=x)
   by (rewrite L;apply at_left).
 assert (Q:selected fresh (length pre+length l+length b) (length r)=y)
   by (rewrite L,R;apply at_right).
 rewrite V,P,Q. unfold old,fresh. rewrite at_left,at_right.
 rewrite <-length_app,(app_assoc pre l),write_exact,<-app_assoc.
 rewrite apply_exact by assumption.
 rewrite length_app,L,<-length_app,<-length_app,(app_assoc pre x),(app_assoc (pre++x) b).
 rewrite apply_exact by assumption. now rewrite <-!app_assoc.
Qed.

(* Same-length does not imply same text. An absent extra receipt is
   justified only if every emitted segment was retained. *)
Fixpoint silent s :=
 match s with []=>true | Keep _::more=>silent more | Replace _::_=>false end.
Theorem no_extra old fresh : length old=length fresh ->
 silent (changes old fresh)=true <-> old=fresh.
Proof.
 revert fresh. induction old as [|x xs IH];intros [|y ys] L;try discriminate;[intuition|].
 injection L as L. cbn [changes]. destruct (Nat.eqb x y) eqn:E.
 - apply eqb_true in E. subst y. cbn [silent]. specialize (IH ys L). split.
   + intro H. f_equal. exact (proj1 IH H).
   + intro H. apply (proj2 IH). now injection H.
 - assert (N:x<>y) by (intro H;subst;rewrite self_equal in E;discriminate).
   destruct (changes xs ys) as [|[u|s] rest];cbn [silent extend];intuition congruence.
Qed.
Print Assumptions all_three.
Print Assumptions no_extra.
