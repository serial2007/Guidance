(* Automatic conversion consumes only complete units of the original
   commit, even when a delimiter opens or closes a modal formula input.
   Context is observed anew at each step. No branch counts back from a
   changed document to infer the remaining text. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Rendering StringEditor NativeEdit
  Rank Balance Bridge Selection Restriction TypingProgram.
Set Implicit Arguments.

Record Context := mode { math:bool; code:bool; space:bool }.
Definition line ch := orb (orb (Nat.eqb ch 10) (Nat.eqb ch 13))
                          (orb (Nat.eqb ch (8*1024+40)) (Nat.eqb ch (8*1024+41))).
Definition cut m ch :=
  splitUnit ch (math m) (code m) (typed ch)
            (andb (space m) (Nat.eqb ch 32)) (line ch).

(* 'space' indicates recognition of a paragraph prefix. There can
   be no second such space within the same run of ordinary letters. *)
Fixpoint plain m (s:Text) :=
  match s with
  | []=>0
  | ch::tail=>if cut m ch then 0 else S (plain m tail)
  end.
Definition pair x y := andb (Nat.eqb x 13) (Nat.eqb y 10).
Definition count m (s:Text) :=
  match s with
  | []=>0
  | x::rest=>
    if cut m x then
      match rest with []=>1 | y::_=>if pair x y then 2 else 1 end
    else S (plain m rest)
  end.

Theorem ordinary_bound m s : plain m s<=length s.
Proof.
  induction s;[constructor|]. cbn [plain length]. destruct (cut _ _);auto using le_0_n, le_n_S.
Qed.
Theorem progress m x xs : 0<count m (x::xs) /\ count m (x::xs)<=length (x::xs).
Proof.
  cbn [count length]. destruct (cut m x).
  - destruct xs as [|y tail];[repeat split;constructor|].
    cbn [length]. destruct (pair x y);split;repeat apply le_n_S;auto using le_0_n.
  - split;[apply le_n_S,le_0_n|apply le_n_S,ordinary_bound].
Qed.

Fixpoint allPlain m (s:Text) :=
  match s with []=>true | ch::tail=>andb (negb (cut m ch)) (allPlain m tail) end.
Lemma ends_at_boundary m s :
  allPlain m (firstn (plain m s) s)=true /\
  match skipn (plain m s) s with []=>True | ch::_=>cut m ch=true end.
Proof.
  induction s as [|x xs [A B]];[now split|].
  cbn [plain]. destruct (cut m x) eqn:H;[now split|].
  cbn [firstn skipn allPlain]. rewrite H,A. auto.
Qed.
Theorem isolated m x xs : let s:=x::xs in let run:=firstn (count m s) s in
  (run=[x] /\ cut m x=true) \/ run=13::[10] \/ allPlain m run=true.
Proof.
  cbn [count]. cbn zeta. cbn [count]. destruct (cut m x) eqn:H.
  - destruct xs as [|y xs];[now left|]. destruct (pair x y) eqn:E;[|now left].
    unfold pair in E. apply Damage.andb_iff in E as [L R]. apply eqb_true in L,R. subst.
    right. now left.
  - right;right. cbn [firstn allPlain]. now rewrite H,(proj1 (ends_at_boundary m xs)).
Qed.

Lemma allAgain m s : allPlain m s=true -> count m s=length s.
Proof.
  assert (L:forall t,allPlain m t=true -> plain m t=length t).
  { induction t;[reflexivity|]. cbn [allPlain plain length].
    destruct (cut m a);[discriminate|]. intro H. now rewrite IHt. }
  destruct s as [|x xs];[reflexivity|]. cbn [allPlain count length].
  destruct (cut m x);[discriminate|]. intro H. now rewrite L.
Qed.
Theorem no_resplit m x xs :
  let s:=x::xs in let run:=firstn (count m s) s in count m run=length run.
Proof.
  cbn zeta. destruct (isolated m x xs) as [[E C]|[E|P]].
  - rewrite E. cbn [count]. now rewrite C.
  - rewrite E. destruct m as [[] [] []];reflexivity.
  - now apply allAgain.
Qed.

(* Context may change after every dispatch. In particular a formula
   opener transfers the remainder to the formula input, and its closing
   delimiter transfers it back without replaying the prefix. *)
Require Import InputMethod.
Section Stream.
Context {State:Type}.
Variable context : State -> Text -> Context.
Variable deliver : State -> Text -> State.
Fixpoint dispatch fuel st (s:Text) : list Text :=
  match fuel,s with
  | 0,_ | _,[]=>[]
  | S n,x::xs=>
    let extent:=count (context st s) s in
    let run:=firstn extent s in
    run::dispatch n (deliver st run) (skipn extent s)
  end.
Lemma tail_length n s : length (skipn n (s:Text))=length s-n.
Proof. revert s;induction n;intros [|x xs];try reflexivity;apply IHn. Qed.
Theorem exactly_once fuel : forall s st, length s<=fuel ->
  flat_map (fun x=>x) (dispatch fuel st s)=s /\
  length (dispatch fuel st s)<=length s.
Proof.
  induction fuel as [|n IH];intros [|x xs] st H;try solve [now split|inversion H].
  set (m:=context st (x::xs)). set (w:=count m (x::xs)).
  destruct (progress m x xs) as [A B]. fold w in A,B.
  assert (T:length (skipn w (x::xs))<=length xs).
  { rewrite tail_length. destruct w;[inversion A|]. cbn [length Nat.sub]. apply InputMethod.decrease. }
  cbn [dispatch flat_map]. fold m w.
  destruct (IH _ (deliver st (firstn w (x::xs))) (trans T (le_S_n _ _ H))) as [U L].
  split;[rewrite U;apply take_drop|]. now apply le_n_S,(trans L T).
Qed.
End Stream.
Print Assumptions no_resplit.
Print Assumptions exactly_once.

(* No cut between two non-command units, in particular the UTF-16
   units of a supplementary scalar. Nor between a CR and its LF. *)
Definition indivisible m a b :=
  pair a b=true \/ (cut m a=false /\ cut m b=false).
Definition atMost (m:Context) (xs ys:Text) :=
  forall a b l r, xs=l++[a] -> ys=b::r -> ~indivisible m a b.
Lemma last_plain m l a : allPlain m (l++[a])=true -> cut m a=false.
Proof.
  induction l as [|x l IH];cbn [app allPlain].
  - destruct (cut m a);auto;discriminate.
  - destruct (cut m x);[discriminate|auto].
Qed.
Lemma crlf m : cut m 13=cut m 10.
Proof. destruct m as [[] [] []];reflexivity. Qed.
Theorem seam m x xs :
  let s:=x::xs in let n:=count m s in atMost m (firstn n s) (skipn n s).
Proof.
  intros s n. unfold atMost,n,s. cbn [count]. destruct (cut m x) eqn:E.
  - destruct xs as [|y ys];[intros a b l r H K;discriminate|].
    destruct (pair x y) eqn:P.
    + unfold pair in P. apply Damage.andb_iff in P as [X Y]. apply eqb_true in X,Y.
      subst x y. intros a b [|u [|v rest]] r Q K D;cbn [firstn app] in Q;try discriminate.
      2: { destruct rest;discriminate. }
      injection Q as _ A. subst a. rewrite crlf in E.
      destruct D as [D|[D _]];[discriminate|congruence].
    + intros a b [|u rest] r Q K D;cbn [firstn app] in Q;[|destruct rest;discriminate].
      injection Q as A. injection K as B _. subst a b. destruct D as [D|[D _]]; congruence.
  - intros a b l r Q K D. cbn [skipn] in K. cbn [firstn] in Q.
    destruct (ends_at_boundary m xs) as [L T]. rewrite K in T.
    destruct D as [D|[_ B]];[|congruence]. unfold pair in D.
    apply Damage.andb_iff in D as [A B]. apply eqb_true in A,B. subst a b.
    assert (C:allPlain m (x::firstn (plain m xs) xs)=true) by (cbn [allPlain];now rewrite E,L).
    rewrite Q in C. apply last_plain in C. rewrite crlf in C. congruence.
Qed.
Print Assumptions seam.

Lemma either a b : orb a b=true -> a=true \/ b=true.
Proof. destruct a,b;cbn;auto;discriminate. Qed.
Lemma controls_below m ch : cut m ch=true -> Nat.leb ch (8*1024+41)=true.
Proof.
  destruct m as [[] [] []];unfold cut,splitUnit,line,typed;cbn [math code space andb];
    intro H; repeat match goal with
    | H:orb _ _=true |- _ => apply either in H as [H|H]
    end;try discriminate;apply eqb_true in H;subst;reflexivity.
Qed.
Theorem complete_scalars m ch : Nat.ltb (8*1024+41) ch=true -> cut m ch=false.
Proof.
  intro L. destruct (cut m ch) eqn:H;[|reflexivity].
  apply controls_below in H. rewrite (less_false _ _ H) in L. discriminate.
Qed.

(* Selected input may temporarily paint a single caret. The original
   direction remains authoritative for the edit and all action filters. *)
Definition eligibleNow selection readOnly temporary replacing literal :=
  eligible selection readOnly temporary replacing literal.
Theorem dispatch_policy selecting locked temporary replacing literal :
  eligibleNow selecting locked temporary replacing literal=true <->
  selecting=false /\ locked=false /\ temporary=false /\ replacing=false /\ literal=false.
Proof.
  destruct selecting,locked,temporary,replacing,literal;cbn;intuition discriminate.
Qed.
Theorem reattach holding attached empty same showing :
  activeSelection holding attached empty same showing=true <->
  holding=true /\ attached=true /\ empty=true /\ same=true /\ showing=true.
Proof. destruct holding,attached,empty,same,showing;cbn;intuition discriminate. Qed.
Definition collapsed (a:Attention) :=
  let i:=lowerEdge (origin a) (caret a) in attention i i (attributes a).
Record Overlay := overlay { drawn:Attention; pending:option Attention }.
Definition selection w := match pending w with Some p=>p | None=>drawn w end.
Definition openSelection a := negb (Nat.eqb (origin a) (caret a)).
Definition active w := match pending w with Some _=>true|_=>false end.
Definition update w writing preview :=
  if restoreSelection (active w) writing preview then overlay (selection w) None
  else if suspendSelection (openSelection (drawn w)) writing preview
       then overlay (collapsed (drawn w)) (Some (drawn w)) else w.
Definition valid w := match pending w with
  | None=>True
  | Some a=>drawn w=collapsed a /\ openSelection a=true
  end.
Theorem preedit_invariant w writing preview :
  valid w ->
  let out:=update w writing preview in
  valid out /\ selection out=selection w /\
  (writing=true \/ preview=false -> out=overlay (selection w) None) /\
  (writing=false -> preview=true -> openSelection (drawn out)=false).
Proof.
  destruct w as [c [old|]]; cbn [valid pending drawn selection].
  - intros [E O]. subst c.
    assert (K:openSelection (collapsed old)=false).
    { unfold openSelection,collapsed. cbn [origin caret]. now rewrite self_equal. }
    destruct writing,preview;unfold update;cbn [drawn active pending restoreSelection
      suspendSelection selection valid negb andb orb];rewrite ?K;cbn [suspendSelection andb negb valid pending drawn];intuition discriminate.
  - intros _. unfold update. cbn [drawn active pending restoreSelection andb].
    assert (K:openSelection (collapsed c)=false).
    { unfold openSelection,collapsed. cbn [origin caret]. now rewrite self_equal. }
    destruct (openSelection c) eqn:O,writing,preview;
      cbn [drawn active pending restoreSelection suspendSelection selection valid negb andb orb];
      rewrite ?K,?O; intuition discriminate.
Qed.
Print Assumptions preedit_invariant.
Print Assumptions complete_scalars.
