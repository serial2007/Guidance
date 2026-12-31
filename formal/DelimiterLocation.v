(* The parser supplies a bounded UTF-16 view. The specification below
   consumes it from an actual opening unit. In particular it does not
   assume that either the candidate closing position or the pair exists. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender SourceLex LocationProgram LocationLoop MathScope.
Set Implicit Arguments.

(* Independent lexical rules. Inside a quote only its own terminator
   matters. A backslash in HTML is ordinary. Outside opaque regions,
   nesting is allowed only in labels and destinations. *)
Definition protected k (st:State) u :=
  match k with
  | Label=>0
  | Tag=>if orb (Nat.eqb u 34) (Nat.eqb u 39) then u else 0
  | Target=>match depth st with
    | S _=>0
    | 0=>if orb (initial st) (white (previous st)) then
         if Nat.eqb u 60 then 62 else
         if orb (Nat.eqb u 34) (Nat.eqb u 39) then u else 0
         else 0 end
  end.

Definition readUnit k st u :=
  let d:=depth st in let q:=quote st in
  let keep a b e:=Some (state a b e false u) in
  if escaped st then keep d q false else
  if andb (negb (isTag k)) (Nat.eqb u 92) then keep d q true else
  match q with
  | S _=>keep d (if Nat.eqb u q then 0 else q) false
  | 0=>match protected k st u with
    | S t=>keep d (S t) false
    | 0=>if Nat.eqb u (closer k) then
           match d with 0=>None | S a=>keep a 0 false end
         else keep (if andb (negb (isTag k)) (Nat.eqb u (opener k))
                    then S d else d) 0 false
    end
  end.

Lemma quoting k st u :
  let '(a,b):=quotes k st u in
  (if orb a b then Some (if a then 62 else u) else None) =
  match protected k st u with 0=>None | S x=>Some (S x) end.
Proof.
  destruct st as [d q e i p]. destruct k,d;
    cbn [quotes protected depth previous initial isTarget isTag];
    change (Nat.eqb 0 0) with true;
    try match goal with |-context [Nat.eqb (S ?n) 0] => change (Nat.eqb (S n) 0) with false end;
    destruct (orb i (white p));destruct u;
    try reflexivity; destruct (Nat.eqb (S u) 60), (orb (Nat.eqb (S u) 34) (Nat.eqb (S u) 39));reflexivity.
Qed.

Theorem step_exact k st u : transition k st u=readUnit k st u.
Proof.
  pose proof (quoting k st u) as Q.
  unfold transition,readUnit,step.
  destruct (quotes k st u) as [a b].
  destruct (escaped st);[reflexivity|].
  destruct (andb (negb (isTag k)) (Nat.eqb u 92));[reflexivity|].
  destruct (quote st) as [|q];[|now destruct (Nat.eqb u (S q))].
  destruct (orb a b), (protected k st u);try discriminate.
  - injection Q as Q. cbn [Nat.eqb negb]. now rewrite Q.
  - cbn [Nat.eqb negb]. destruct (Nat.eqb u (closer k)).
    + now destruct (depth st).
    + now destruct (andb (negb (isTag k)) (Nat.eqb u (opener k))).
Qed.

Definition exposed st := depth st=0 /\ quote st=0 /\ escaped st=false.
Lemma unprotected k st : protected k st (closer k)=0.
Proof. destruct k;try reflexivity. unfold protected. destruct (depth st);
  [now destruct (orb (initial st) (white (previous st)))|reflexivity]. Qed.

Theorem terminal k st u :
  transition k st u=None <-> u=closer k /\ exposed st.
Proof.
  rewrite step_exact. unfold readUnit,exposed. split.
  - destruct (escaped st);[discriminate|].
    destruct (andb _ _);[discriminate|]. destruct (quote st);[|discriminate].
    destruct (protected k st u);[|discriminate]. destruct (Nat.eqb u (closer k)) eqn:C;
      [|discriminate]. destruct (depth st);[|discriminate].
    intro. repeat split. now apply eqb_true.
  - intros [-> [D [Q E]]]. rewrite D,Q,E,unprotected,eq_refl_nat. now destruct k.
Qed.

Inductive Prefix k : State -> Text -> State -> Prop :=
| Empty st : Prefix k st [] st
| More st u next rest final :
    barrier k st u=false -> readUnit k st u=Some next -> Prefix k next rest final ->
    Prefix k st (u::rest) final.

Lemma zero n : n+0=n.
Proof. induction n;cbn;congruence. Qed.
Lemma succ n m : n+S m=S (n+m).
Proof. induction n;cbn;congruence. Qed.

(* A match is exactly a prefix which stays inside its owner followed
   by an exposed closer. Its absolute index counts ALL source units,
   including escaped punctuation and invisible delimiters. *)
Lemma not_barrier k st : barrier k st (closer k)=false.
Proof. unfold barrier. destruct k;cbn [isTag closer];try reflexivity.
  now destruct (negb (negb (Nat.eqb (quote st) 0))). Qed.
Theorem first_eligible k s : forall st pos at_,
  locate k st pos s=Some at_ <->
  exists front tail final, s=front++closer k::tail /\ Prefix k st front final /\
                           exposed final /\ at_=pos+length front.
Proof.
  induction s as [|u s IH];intros st pos at_;split.
  - discriminate.
  - intros [[|x xs] [tail [final [E _]]]];discriminate.
  - cbn [locate]. destruct (barrier k st u) eqn:B;[discriminate|].
    destruct (transition k st u) as [next|] eqn:T.
    + intro H. apply IH in H as [front [tail [final [-> [P [F L]]]]]].
      exists (u::front),tail,final. split;[reflexivity|]. split.
      * econstructor;[exact B|now rewrite <-step_exact;exact T|exact P].
      * split;[exact F|]. cbn [length]. now rewrite succ.
    + intro H. apply terminal in T as [-> X]. injection H as H.
      exists [],s,st. split;[reflexivity|]. split;[constructor|].
      split;[exact X|]. cbn [length]. now rewrite zero.
  - intros [front [tail [final [E [P [F L]]]]]]. subst at_.
    inversion P;subst;inversion E;subst;cbn [locate length].
    + rewrite not_barrier,(proj2 (terminal _ _ _) (conj eq_refl F)),zero. reflexivity.
    + match goal with H:barrier _ _ _=false |- _ => rewrite H end.
      rewrite step_exact. match goal with H:readUnit _ _ _=Some _ |- _ => rewrite H end.
      rewrite succ. apply IH. exists rest,tail,final. auto.
Qed.

Definition PairAt k pos s at_ :=
  exists body tail final, s=opener k::body++closer k::tail /\
    Prefix k start body final /\ exposed final /\ at_=S pos+length body.

Theorem paired k pos s at_ : close k pos s=Some at_ <-> PairAt k pos s at_.
Proof.
  destruct s as [|x xs].
  1: split;[discriminate|intros [? [? [? [E _]]]];discriminate].
  cbn [close]. split.
  - destruct (Nat.eqb x (opener k)) eqn:E;[|discriminate].
    apply eqb_true in E. subst x. intro H. apply first_eligible in H.
    destruct H as [b [t [f [-> A]]]]. exists b,t,f. auto.
  - intros [b [t [f [E A]]]]. inversion E;subst.
    rewrite eq_refl_nat. apply first_eligible. exists b,t,f. auto.
Qed.

Theorem no_invented_pair k pos s :
  close k pos s=None <-> forall at_, ~PairAt k pos s at_.
Proof.
  split.
  - intros H n P. apply paired in P. congruence.
  - intro H. destruct (close k pos s) eqn:C;[|reflexivity].
    exfalso. apply (H n). now apply paired.
Qed.
Theorem unique_pair k pos s a b :
  PairAt k pos s a -> PairAt k pos s b -> a=b.
Proof. intros L R. apply paired in L,R. congruence. Qed.
Print Assumptions paired.
Print Assumptions no_invented_pair.
Print Assumptions unique_pair.
