(* Refinement of Markdown::ParserBytes. The input is the actual sequence
   of UTF-16 units, not a pre-split list of scalars or supplied offsets. *)
From Corelib Require Import Lists.ListDef Init.Byte Init.Nat.
Require Import EditRender Operations StringEditor Rank Balance Restriction Damage Bridge
               ParserBytesProgram.
Set Implicit Arguments.
Local Set Warnings "-abstract-large-number".

Lemma sub_identity n : n-n=0.
Proof. induction n;auto. Qed.
Lemma sub_upper n m : n-m<=n.
Proof. revert m. induction n;intros [|m];try apply le_n;cbn;auto using le_S. Qed.
Lemma pred_step k d : S k<=d -> d-k=S (d-S k).
Proof.
 revert d. induction k;intros [|d] H;try solve [inversion H].
 - cbn. destruct d;reflexivity.
 - exact (IHk d (le_S_n _ _ H)).
Qed.

Lemma div_loop n : forall d q rem, rem<=d ->
 let '(x,r):=Nat.divmod n d q rem in
 r<=d /\ x*(S d)+(d-r)=q*(S d)+(d-rem)+n.
Proof.
 induction n as [|n IH];intros d q rem B.
 - cbn [Nat.divmod]. now rewrite <-plus_n_O.
 - destruct rem as [|rem];cbn [Nat.divmod].
   + specialize (IH d (S q) d (le_n _)).
     rewrite sub_identity,<-plus_n_O in IH.
     change (S d+q*S d) with (S (d+q*S d)) in IH.
     replace (d-0) with d by (destruct d;reflexivity).
     rewrite (comm (q*S d) d),<-plus_n_Sm. exact IH.
   + specialize (IH d q rem (le_S_n _ _ (le_S _ _ B))).
     rewrite (pred_step B),<-plus_n_Sm in IH. rewrite <-plus_n_Sm. exact IH.
Qed.
Lemma parts n d : n mod (S d)<=d /\ n/(S d)*(S d)+n mod (S d)=n.
Proof.
 pose proof (@div_loop n d 0 d (le_n _)) as H.
 rewrite sub_identity in H. unfold Nat.div,Nat.modulo.
 destruct (Nat.divmod n d 0 d) as [q r]. split;[apply sub_upper|exact (proj2 H)].
Qed.
Lemma scale_mono a b d : a<=b -> a*d<=b*d.
Proof.
 intro L. induction L;[apply le_n|].
 eapply trans;[exact IHL|]. change (m*d<=d+m*d). rewrite comm. apply plus_left.
Qed.
Lemma quotient_lt n limit d : n<limit*(S d) -> n/S d<limit.
Proof.
 intro H. destruct (Nat.ltb (n/S d) limit) eqn:B;[now apply le_bool|].
 apply less_true,le_bool in B. exfalso. apply (@no_cycle n).
 eapply trans;[exact H|]. eapply trans;[exact (scale_mono (S d) B)|].
 pose proof (plus_left (n/S d*S d) (n mod (S d))) as A. now rewrite (proj2 (parts n d)) in A.
Qed.
Lemma times_right d a b : a<=b -> d*a<=d*b.
Proof. intro H. induction d;[apply le_n|]. cbn [Nat.mul]. now apply plus_both. Qed.
Lemma invalid_width c d : c<65536 -> pair c d=false -> scalar c d<65536.
Proof.
 intros H P. unfold pair in P. unfold scalar. rewrite P.
 destruct (orb _ _);[apply le_bool;reflexivity|exact H].
Qed.
Lemma pair_width c d : pair c d=true ->
 65536<=scalar c d /\ scalar c d<1114112.
Proof.
 intro P. unfold pair in P. unfold scalar. rewrite P. split.
 - eapply trans;[apply plus_left|apply plus_left].
 - pose proof (plus_both (plus_both (le_n 65536) (times_right 1024 (proj1 (parts c 1023))))
                    (proj1 (parts d 1023))) as A.
   eapply trans;[apply le_n_S;exact A|]. apply le_bool. vm_compute. reflexivity.
Qed.
Lemma digits_bound z x y : x<=y -> digits z x<=digits true y.
Proof.
 intro H. unfold digits. apply plus_both;[apply plus_both;[destruct z;cbn;auto|exact H]|exact H].
Qed.
Lemma byte_bound b n m : n<=m ->
 packByte b n<=packByte xff m.
Proof.
 intro B. unfold packByte. destruct (to_bits b) as [a [b0 [c [d [e [f [g h]]]]]]].
 cbn [to_bits]. repeat apply digits_bound. exact B.
Qed.
Lemma word_bound c : unit c<65536.
Proof.
 unfold unit. eapply trans;[apply le_n_S;apply byte_bound;apply byte_bound;apply (le_n 0)|].
 apply le_bool. vm_compute. reflexivity.
Qed.

Fixpoint bounded (s:Text) :=
 match s with []=>True | c::t=>c<65536 /\ bounded t end.
Theorem words_fit s : bounded (units s).
Proof. induction s as [|c s IH];[exact I|]. split;[apply word_bound|exact IH]. Qed.

(* Parser input pointer walk. Each continuation contributes no UTF-16
   rank. An ASCII syntax byte can only come from that same original unit. *)
Definition trail b:=andb (Nat.leb 128 b) (Nat.ltb b 192).
Definition increment b:=if trail b then 0 else if Nat.leb 240 b then 2 else 1.
Fixpoint advance (bs:Text) :=
 match bs with []=>0 | b::rest=>increment b+advance rest end.
Lemma advance_append xs ys : advance (xs++ys)=advance xs+advance ys.
Proof. induction xs;cbn [app advance];[reflexivity|]. now rewrite IHxs,assoc. Qed.
Lemma cont_range n :
 128<=continuation n /\ continuation n<192.
Proof.
 unfold continuation. split;[apply plus_left|].
 apply le_n_S. exact (plus_both (le_n 128) (proj1 (parts n 63))).
Qed.
Lemma cont_zero n : increment (continuation n)=0.
Proof.
 unfold increment,trail. destruct (cont_range n) as [L R].
 apply le_bool in L,R. unfold Nat.ltb. now rewrite L,R.
Qed.
Lemma ascii_step c : c<128 -> increment c=1.
Proof.
 intro L. unfold increment,trail.
 assert (A:Nat.leb 128 c=false).
 { destruct (Nat.leb 128 c) eqn:E;[|reflexivity]. apply le_bool in E.
   exact (False_rect _ (no_cycle (trans L E))). }
 assert (B:Nat.leb 240 c=false).
 { destruct (Nat.leb 240 c) eqn:E;[|reflexivity]. apply le_bool in E.
   exfalso. apply (@no_cycle c). eapply trans;[exact L|]. eapply trans;[|exact E]. apply le_bool;reflexivity. }
 now rewrite A,B.
Qed.
Lemma bmp_step c : 192<=c -> c<240 -> increment c=1.
Proof.
 intros L R. unfold increment,trail. apply le_bool,less_false in L.
 assert (B:Nat.leb 240 c=false).
 { destruct (Nat.leb 240 c) eqn:E;[|reflexivity]. apply le_bool in E.
   exact (False_rect _ (no_cycle (trans R E))). }
 rewrite L,B. now destruct (Nat.leb 128 c).
Qed.
Lemma wide_step c : 240<=c -> increment c=2.
Proof.
 intro L. unfold increment,trail.
 assert (B:192<=c) by (eapply trans;[|exact L];apply le_bool;reflexivity).
 apply le_bool,less_false in B. apply le_bool in L. rewrite B,L. now destruct (Nat.leb 128 c).
Qed.
Lemma small_packet v : v<65536 -> advance (put v)=1 /\ length (put v)<=3.
Proof.
 intro V. unfold put. destruct (Nat.ltb v 128) eqn:A.
 - apply le_bool in A. cbn [length advance]. rewrite (ascii_step A). repeat constructor.
 - destruct (Nat.ltb v 2048) eqn:B.
   + apply le_bool in B. cbn [length advance]. rewrite cont_zero.
     rewrite bmp_step;[repeat constructor|apply plus_left|].
     eapply trans;[apply le_n_S; apply plus_both;[apply le_n|exact (le_S_n _ _ (@quotient_lt v 32 63 B))]|].
     apply le_bool;reflexivity.
   + apply le_bool in V. change (Nat.ltb v 65536=true) in V. rewrite V. cbn [advance length]. rewrite !cont_zero.
     rewrite bmp_step;[repeat constructor| |].
     * eapply trans;[|apply plus_left]. apply le_bool;reflexivity.
     * apply le_bool in V. apply le_n_S.
       exact (plus_both (le_n 224) (le_S_n _ _ (@quotient_lt v 16 4095 V))).
Qed.
Lemma wide_packet v : 65536<=v -> v<1114112 ->
 advance (put v)=2 /\ length (put v)=4 /\ 240+v/262144<245.
Proof.
 intros L U.
 assert (B:2048<=v) by (eapply trans;[|exact L];apply le_bool;reflexivity).
 assert (A:128<=v) by (eapply trans;[|exact B];apply le_bool;reflexivity).
 apply le_bool,less_false in A,B,L.
 unfold put. rewrite A,B,L. cbn [advance length].
 rewrite !cont_zero,wide_step by apply plus_left.
 split;[reflexivity|]. split;[reflexivity|]. apply le_n_S. change (240+v/262144<=240+4). apply plus_both;[apply le_n|].
 apply le_S_n. apply (@quotient_lt v 5 262143). eapply trans;[exact U|]. apply le_bool;vm_compute;reflexivity.
Qed.

Lemma two_units c d : pair c d=true ->
 advance (put (scalar c d))=2 /\ length (put (scalar c d))=4.
Proof.
 intro E. destruct (pair_width c d E) as [L R].
 destruct (wide_packet L R) as [A [B _]]. auto.
Qed.
Lemma one_unit c d : c<65536 -> pair c d=false ->
 advance (put (scalar c d))=1 /\ length (put (scalar c d))<=3.
Proof. intros L E. exact (small_packet (invalid_width d L E)). Qed.
Lemma terminal c : pair c 0=false.
Proof. unfold pair. destruct (high c);reflexivity. Qed.

Theorem advance_encode s : bounded s -> advance (encode s)=length s.
Proof.
 revert s. fix IH 1. intros [|c tail] H;[reflexivity|].
 pose proof (IH tail (proj2 H)) as D. destruct tail as [|d t].
 - exact (proj1 (one_unit 0 (proj1 H) (terminal c))).
 - change (advance (put (scalar c d)++(if pair c d then encode t else encode (d::t)))=S (S (length t))).
   rewrite advance_append. destruct (pair c d) eqn:P.
   + rewrite (proj1 (two_units c d P)),(IH t (proj2 (proj2 H))). reflexivity.
   + rewrite (proj1 (one_unit d (proj1 H) P)),D. reflexivity.
Qed.

(* Prove the local array bound for any chunk size. Paired high/low
   units can overshoot the input window by exactly one, never the array. *)
Definition capacity k:=k*3+1.
Lemma fit_more k n : n<=3 -> n+capacity k<=capacity (S k).
Proof.
 intro H. unfold capacity. change (n+(k*3+1)<=3+k*3+1).
 rewrite assoc. now apply plus_both;[apply plus_both|].
Qed.
Lemma fit_pair k part rest t :
 batchOf (Nat.pred k) t=(part,rest) ->
 length part<=capacity (Nat.pred k) -> 4+length part<=capacity (S k).
Proof.
 destruct k as [|k];intros E L.
 - injection E as E _. subst. apply le_n.
 - change (4+length part<=6+capacity k).
   apply plus_both;[repeat constructor|exact L].
Qed.
Lemma deplete k s :
 let '(part,rest):=batchOf k s in bounded s ->
 bounded rest /\ length rest<=length s /\
 (0<k -> s<>[] -> length rest<length s) /\
 length part<=capacity k /\ encode s=part++encode rest.
Proof.
 revert k s. fix IH 2. intros k s. destruct k as [|k].
 - cbn [batchOf]. intros B. split;[exact B|]. split;[apply le_n|].
   split;[intro L;inversion L|]. split;[apply le_0_n|reflexivity].
 - destruct s as [|c tail];[|pose proof (IH k tail) as Short;destruct tail as [|d t]].
   + cbn [batchOf]. intros B. repeat split;try apply le_n;try apply le_0_n;congruence.
   + cbn [batchOf].
     rewrite terminal. assert (E:batchOf k []=([],[])) by now destruct k.
     rewrite E. cbn zeta iota. intro B.
     assert (Z:forall a:Text,a++[]=a) by (induction a;cbn;congruence). rewrite !Z. repeat split;try apply le_0_n;try apply le_n.
     * intros;apply le_n.
     * eapply trans;[exact (proj2 (one_unit 0 (proj1 B) (terminal c)))|].
       eapply trans;[|apply (fit_more k (le_n 3))]. apply plus_left.
   + cbn [batchOf]. destruct (pair c d) eqn:P.
     * pose proof (IH (Nat.pred k) t) as L.
       destruct (batchOf (Nat.pred k) t) as [a b] eqn:O. cbn [skipn]. rewrite O. intro B.
       destruct (L (proj2 (proj2 B))) as [Q [R [_ [F G]]]].
       split;[exact Q|]. split;[apply le_S,le_S;exact R|]. split.
       -- intros. apply le_n_S,le_S. exact R.
       -- split.
          ++ rewrite length_app,(proj2 (two_units c d P)). exact (@fit_pair k a b t O F).
          ++ change (put (scalar c d)++(if pair c d then encode t else encode (d::t))=(put (scalar c d)++a)++encode b).
             rewrite P,G. apply app_assoc.
     * rename Short into L.
       destruct (batchOf k (d::t)) as [a b]. intro B.
       destruct (L (proj2 B)) as [Q [R [_ [F G]]]].
       split;[exact Q|]. split;[apply le_S;exact R|]. split.
       -- intros. apply le_n_S. exact R.
       -- split.
          ++ rewrite length_app. eapply trans;[apply plus_both;[apply le_n|exact F]|].
             apply fit_more. exact (proj2 (one_unit d (proj1 B) P)).
          ++ change (put (scalar c d)++(if pair c d then encode t else encode (d::t))=(put (scalar c d)++a)++encode b).
             rewrite P,G. apply app_assoc.
Qed.

(* A bounded expansion of the outer loop, where None denotes an
   incomplete run. The bound counts input units, not bytes. *)
Fixpoint produce fuel s : option Text :=
 match s with []=>Some [] | _::_=>
 match fuel with
 | 0=>None
 | S k=>let '(block,rest):=batchOf batch s in
        if Nat.leb (length block) (capacity batch) then
          match produce k rest with Some later=>Some (block++later) | None=>None end
        else None
 end end.
Theorem all_batches fuel : forall s, bounded s -> length s<=fuel ->
 produce fuel s=Some (encode s).
Proof.
 induction fuel as [|n IH];intros [|c s] B F;try reflexivity;try solve [inversion F].
 pose proof (deplete batch (c::s)) as D.
 change (match batchOf batch (c::s) with
         | (b,r)=>if Nat.leb (length b) (capacity batch) then
               match produce n r with Some rest=>Some (b++rest) | None=>None end
             else None end=Some (encode (c::s))).
 destruct (batchOf batch (c::s)) as [b r].
 destruct (D B) as [R [_ [L [K E]]]]. apply le_bool in K.
 assert (A:0<batch) by (apply le_bool;reflexivity).
 assert (P:c::s<>[]) by discriminate.
 rewrite K,E,(IH r R (le_S_n _ _ (trans (L A P) F))). reflexivity.
Qed.

Theorem parser_bytes s :
 let src:=units s in
 produce (length src) src=Some (encode src) /\ advance (encode src)=length src.
Proof. split;[apply all_batches;[apply words_fit|apply le_n]|apply advance_encode,words_fit]. Qed.
Print Assumptions parser_bytes.
