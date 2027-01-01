(* Reconstruct InlineRows::shield's lead-byte walk. A virtual entry for
   a low surrogate keeps the source rank; it is never a byte address.
   This list is a proof device, not a C++ per-character allocation. *)
From Corelib Require Import Lists.ListDef Init.Nat.
Require Import EditRender Operations Rank Balance StringEditor Restriction
 InlineProgram InlineScope ScopeBoundaries ParserBytesProgram ParserBytes.
Set Implicit Arguments.
Local Set Warnings "-abstract-large-number".

Definition Slot := option (nat*nat).
Definition slots p b : list Slot :=
 match increment b with 0=>[] | 1=>[Some (p,b)] | _=>Some (p,b)::None::[] end.
Fixpoint walk p bs :=
 match bs with []=>[] | b::t=>slots p b++walk (S p) t end.

Lemma walk_step p b : length (slots p b)=byteStep (trail b) b.
Proof.
 unfold slots,increment,byteStep. now destruct (trail b),(Nat.leb 240 b).
Qed.
Lemma walk_length p bs : length (walk p bs)=ParserBytes.advance bs.
Proof.
 revert p. induction bs as [|b t IH];intro p;[reflexivity|].
 cbn [walk ParserBytes.advance]. rewrite length_app,IH,walk_step. reflexivity.
Qed.
Lemma walk_join l r : forall p,
 walk p (l++r)=walk p l++walk (p+length l) r.
Proof.
 induction l as [|b t IH];intro p.
 - now rewrite <-plus_n_O.
 - cbn [app walk length]. rewrite IH,<-app_assoc,<-plus_n_Sm. reflexivity.
Qed.
Definition ascii c:=if Nat.ltb c 128 then Some c else None.
Definition asAscii (v:Slot):=match v with None=>None | Some (_,c)=>ascii c end.
Definition plain (bs:Text) p:=map asAscii (walk p bs).
Lemma joined_plain l r p :
 plain (l++r) p=plain l p++plain r (p+length l).
Proof. unfold plain. rewrite walk_join. apply map_concat. Qed.
Lemma at_least n a : a<=n -> Nat.ltb n a=false.
Proof. intros H. now apply less_false,le_bool. Qed.
Lemma above_ascii a b : 128<=a -> ascii (a+b)=None.
Proof.
 intro H. unfold ascii. rewrite at_least;[reflexivity|].
 exact (trans H (plus_left _ _)).
Qed.
Lemma plain_tail b p t : plain (continuation b::t) p=plain t (S p).
Proof.
 unfold plain. cbn [walk]. unfold slots. now rewrite cont_zero.
Qed.
Lemma prefix_two v : v<2048 -> increment (192+v/64)=1.
Proof.
 intro V. apply bmp_step;[apply plus_left|].
 eapply trans;[apply le_n_S;apply plus_both;[apply le_n|exact (le_S_n _ _ (@quotient_lt v 32 63 V))]|].
 apply le_bool. reflexivity.
Qed.
Lemma prefix_three v : v<65536 -> increment (224+v/4096)=1.
Proof.
 intro V. apply bmp_step.
 - eapply trans;[|apply plus_left]. apply le_bool. reflexivity.
 - apply le_n_S. exact (plus_both (le_n 224) (le_S_n _ _ (@quotient_lt v 16 4095 V))).
Qed.
Lemma plain_packet v p :
 plain (put v) p=if Nat.ltb v 65536 then [ascii v] else None::None::[].
Proof.
 unfold put. destruct (Nat.ltb v 128) eqn:A.
 - apply le_bool in A.
   assert (L:v<65536) by (eapply trans;[exact A|apply le_bool;reflexivity]).
   unfold plain. cbn [walk]. unfold slots. rewrite (ascii_step A).
   apply le_bool in L. unfold Nat.ltb. now rewrite L.
 - destruct (Nat.ltb v 2048) eqn:B.
   + apply le_bool in B.
     assert (L:v<65536) by (eapply trans;[exact B|apply le_bool;reflexivity]).
     apply le_bool in L. change (Nat.ltb v 65536=true) in L.
     unfold plain. cbn [walk]. unfold slots. rewrite (prefix_two B),L,cont_zero.
     change ([ascii (192+v/64)]=[ascii v]).
     rewrite above_ascii by (apply le_bool;reflexivity). unfold ascii. now rewrite A.
   + destruct (Nat.ltb v 65536) eqn:C.
     * apply le_bool in C. unfold plain. cbn [walk]. unfold slots.
       rewrite (prefix_three C),!cont_zero.
       change ([ascii (224+v/4096)]=[ascii v]).
       rewrite above_ascii by (apply le_bool;reflexivity). unfold ascii. now rewrite A.
     * unfold plain. cbn [walk]. unfold slots.
       rewrite !cont_zero,(wide_step (plus_left _ _)).
       change (ascii (240+v/262144)::None::[]=None::None::[]).
       rewrite above_ascii by (apply le_bool;reflexivity). reflexivity.
Qed.

Lemma surrogate c : high c=true \/ low c=true -> ascii c=None.
Proof.
 intro H. unfold ascii. rewrite at_least;[reflexivity|].
 destruct H as [H|H];unfold high,low in H;apply Damage.andb_iff in H;
 destruct H as [L _];apply le_bool in L.
 all: eapply trans;[|exact L];apply le_bool;reflexivity.
Qed.
Lemma single c d p : c<65536 -> pair c d=false ->
 plain (put (scalar c d)) p=[ascii c].
Proof.
 intros L E. pose proof (invalid_width d L E) as V.
 apply le_bool in V. change (Nat.ltb (scalar c d) 65536=true) in V.
 rewrite plain_packet,V. unfold scalar. unfold pair in E. rewrite E.
 destruct (high c) eqn:A;[rewrite (surrogate c (or_introl A));reflexivity|].
 destruct (low c) eqn:B;[rewrite (surrogate c (or_intror B));reflexivity|reflexivity].
Qed.
Lemma double c d p : pair c d=true ->
 plain (put (scalar c d)) p=ascii c::ascii d::[].
Proof.
 intro E. rewrite plain_packet,(at_least (proj1 (pair_width c d E))).
 unfold pair in E. apply Damage.andb_iff in E. destruct E as [A B].
 rewrite (surrogate c (or_introl A)),(surrogate d (or_intror B)). reflexivity.
Qed.
Theorem every_position s : bounded s -> forall p,
 plain (encode s) p=map ascii s.
Proof.
 revert s. fix IH 1. intros [|c t] L p;[reflexivity|].
 pose proof (IH t (proj2 L)) as small. destruct t as [|d t].
 - exact (single 0 p (proj1 L) (terminal c)).
 - change (plain (put (scalar c d)++(if pair c d then encode t else encode (d::t))) p=
           ascii c::ascii d::map ascii t).
   rewrite joined_plain. destruct (pair c d) eqn:E.
   + rewrite (double c d p E),(IH t (proj2 (proj2 L))). reflexivity.
   + rewrite (single d p (proj1 L) E),small. reflexivity.
Qed.

(* A legal boundary before an ASCII punctuation mark cannot bisect a
   scalar. This includes an unpaired high surrogate immediately before
   the punctuation, and does not use a well-formed-input restriction. *)
Lemma ascii_class c : c<128 -> high c=false /\ low c=false.
Proof.
 intro H. unfold high,low.
 assert (K:forall n,128<=n -> Nat.leb n c=false).
 { intros n L. destruct (Nat.leb n c) eqn:E;[|reflexivity].
   apply le_bool in E. exfalso. exact (@Bridge.no_cycle c (trans H (trans L E))). }
 rewrite (K 55296),(K 56320);try (apply le_bool;reflexivity);now split.
Qed.
Lemma ascii_start c r : c<128 -> encode (c::r)=c::encode r.
Proof.
 intro H. destruct (ascii_class H) as [A B].
 assert (E:Nat.ltb c 128=true) by now apply le_bool.
 destruct r as [|x r].
 - change (put (scalar c 0)=[c]). unfold scalar. rewrite A,B.
   change (put c=[c]). unfold put. now rewrite E.
 - change (put (scalar c x)++(if pair c x then encode r else encode (x::r))=c::encode (x::r)).
   unfold pair,scalar. rewrite A,B.
   change (put c++encode (x::r)=c::encode (x::r)). unfold put. now rewrite E.
Qed.
Lemma before_ascii l c r : c<128 -> encode (l++c::r)=encode l++c::encode r.
Proof.
 intro H. destruct (ascii_class H) as [_ L].
 revert l. fix IH 1. intros [|a t];[now apply ascii_start|].
 pose proof (IH t) as T. destruct t as [|b t].
 - change (put (scalar a c)++(if pair a c then encode r else encode (c::r))=
           put (scalar a 0)++c::encode r).
   unfold scalar,pair. rewrite L,(ascii_start r H).
   destruct (high a);reflexivity.
 - change (put (scalar a b)++(if pair a b then encode (t++c::r) else encode ((b::t)++c::r))=
   (put (scalar a b)++(if pair a b then encode t else encode (b::t)))++c::encode r).
   rewrite <-app_assoc. destruct (pair a b);[now rewrite (IH t)|now rewrite T].
Qed.

Definition position (ss:list Slot) i :=
 match skipn i ss with []=>None | entry::_=>entry end.
Definition byteFor bs i :=
 match position (walk 0 bs) i with
 | None=>length bs | Some (pos,_)=>pos end.
Lemma skip_slots xs ys : skipn (length (xs:list Slot)) (xs++ys)=ys.
Proof. induction xs;[reflexivity|exact IHxs]. Qed.

Theorem exact_position l c r : bounded l -> c<128 ->
 let bs:=encode (l++c::r) in
 position (walk 0 bs) (length l)=Some (length (encode l),c) /\
 byteFor bs (length l)=length (encode l) /\
 skipn (byteFor bs (length l)) bs=c::encode r.
Proof.
 intros B H bs.
 assert (P:position (walk 0 bs) (length l)=Some (length (encode l),c)).
 { unfold bs,position. rewrite (before_ascii l r H),walk_join.
   assert (A:length (walk 0 (encode l))=length l) by (rewrite walk_length;now apply advance_encode).
   rewrite <-A,skip_slots. cbn [walk]. unfold slots. rewrite (ascii_step H). reflexivity. }
 split;[exact P|]. unfold byteFor. rewrite P. split;[reflexivity|].
 unfold bs. rewrite (before_ascii l r H). apply drop_prefix.
Qed.
Print Assumptions every_position.
Print Assumptions exact_position.

Definition boundary l c:=forall p h,l=p++[h] -> pair h c=false.
Lemma boundary_tail a l c : boundary (a::l) c -> boundary l c.
Proof. intros H p h E. apply (H (a::p) h). now rewrite E. Qed.
Lemma join_boundary l c r : boundary l c ->
 encode (l++c::r)=encode l++encode (c::r).
Proof.
 revert l. fix IH 1. intros [|a t] H;[reflexivity|].
 pose proof (boundary_tail H) as T. pose proof (IH t T) as I. destruct t as [|b t].
 - change (put (scalar a c)++(if pair a c then encode r else encode (c::r))=
           put (scalar a 0)++encode (c::r)).
   specialize (H [] a eq_refl). rewrite H. unfold scalar,pair in *.
   rewrite H. now destruct (high a).
 - change (put (scalar a b)++(if pair a b then encode (t++c::r) else encode ((b::t)++c::r))=
   (put (scalar a b)++(if pair a b then encode t else encode (b::t)))++encode (c::r)).
   rewrite <-app_assoc. destruct (pair a b);[now rewrite (IH t (boundary_tail T))|exact (f_equal _ I)].
Qed.

Lemma packet_lead v : v<1114112 ->
 exists b bs,put v=b::bs /\
   increment b=(if Nat.ltb v 65536 then 1 else 2).
Proof.
 intro V. unfold put. destruct (Nat.ltb v 128) eqn:A.
 - apply le_bool in A. do 2 eexists. split;[reflexivity|]. rewrite (ascii_step A).
   assert (B:v<65536) by (eapply trans;[exact A|apply le_bool;reflexivity]).
   apply le_bool in B. unfold Nat.ltb. now rewrite B.
 - destruct (Nat.ltb v 2048) eqn:B.
   + apply le_bool in B. do 2 eexists. split;[reflexivity|]. rewrite (prefix_two B).
     assert (C:v<65536) by (eapply trans;[exact B|apply le_bool;reflexivity]).
     apply le_bool in C. unfold Nat.ltb. now rewrite C.
   + destruct (Nat.ltb v 65536) eqn:C;do 2 eexists;split;try reflexivity.
     * now apply prefix_three,le_bool.
Qed.
Lemma next_lead c d : c<65536 ->
 exists b bs,put (scalar c d)=b::bs /\ increment b=if pair c d then 2 else 1.
Proof.
 intro H. destruct (pair c d) eqn:E.
 - destruct (pair_width c d E) as [L W].
   destruct (packet_lead W) as [b [bs [F I]]]. exists b,bs. rewrite (at_least L) in I. auto.
 - pose proof (invalid_width d H E) as V.
   assert (W:scalar c d<1114112) by (eapply trans;[exact V|apply le_bool;vm_compute;reflexivity]).
   destruct (packet_lead W) as [b [bs [F I]]]. exists b,bs.
   apply le_bool in V. unfold Nat.ltb in I. now rewrite V in I.
Qed.

Theorem all_scalars l c r : bounded l -> c<65536 -> boundary l c ->
 let bs:=encode (l++c::r) in let at_:=length (encode l) in
 byteFor bs (length l)=at_ /\
 skipn at_ bs=encode (c::r) /\
 match r with
 | []=>True
 | d::_=>pair c d=true -> position (walk 0 bs) (S (length l))=None
 end.
Proof.
 intros B U K bs at_.
 assert (E:bs=encode l++encode (c::r)) by now apply join_boundary.
 rewrite E. unfold byteFor,position. rewrite walk_join.
 assert (A:length (walk 0 (encode l))=length l) by (rewrite walk_length;now apply advance_encode).
 assert (S0:forall xs ys:list Slot,skipn (S (length xs)) (xs++ys)=skipn 1 ys).
 { induction xs;[reflexivity|exact IHxs]. }
 split.
 - rewrite <-A,skip_slots. destruct r as [|d r].
   + destruct (next_lead 0 U) as [b [t [F P]]].
     rewrite terminal in P. change (encode [c]) with (put (scalar c 0)).
     rewrite F. cbn [walk]. unfold slots. now rewrite P.
   + destruct (next_lead d U) as [b [t [F P]]].
     change (encode (c::d::r)) with
       (put (scalar c d)++(if pair c d then encode r else encode (d::r))).
     rewrite F. cbn [app walk]. unfold slots. rewrite P. now destruct (pair c d).
 - split;[apply drop_prefix|]. destruct r as [|d r];[exact I|]. intro D.
   rewrite <-A,S0. destruct (next_lead d U) as [b [t [F P]]].
   change (encode (c::d::r)) with
       (put (scalar c d)++(if pair c d then encode r else encode (d::r))).
   rewrite F. cbn [app walk]. unfold slots. now rewrite P,D.
Qed.
Print Assumptions all_scalars.
