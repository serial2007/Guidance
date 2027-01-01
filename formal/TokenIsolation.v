(* A search for the marker in raw Markdown cannot see what happens
   when formatting boundaries disappear. Use a histogram instead.
   No assumption on the order of the surviving author characters. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Damage Selection Reload ScopeBoundaries SourceLex InlineProgram InlineScope MathProgram
 FenceLexer TokenProgram.
Lemma minimum_bound hist fuel : forall best i,best<i ->
 minimum hist i fuel best<i+fuel.
Proof.
 induction fuel;intros best i B;[now rewrite <-plus_n_O|].
 cbn [minimum]. rewrite <-plus_n_Sm. apply IHfuel.
 destruct (Nat.ltb _ _);[apply le_n|apply le_S,B].
Qed.
Lemma chosen_end base count raw :
 (base+choose base count raw)<(base+S count).
Proof.
 unfold choose. unfold lt. rewrite plus_n_Sm.
 apply plus_both;[constructor|exact (minimum_bound (fun j=>tally (base+j) raw) count 0 1 (le_n 1))].
Qed.
Lemma tally_join c s t : tally c (s++t)=tally c s+tally c t.
Proof.
 unfold tally. induction s as [|x s IH];[reflexivity|].
 cbn [app countIf]. rewrite IH. now destruct (Nat.eqb c x).
Qed.
Lemma empty_count c s : any (Nat.eqb c) s=false -> tally c s=0.
Proof.
 unfold tally. induction s as [|x s IH];[reflexivity|].
 cbn [any countIf]. destruct (Nat.eqb c x);[discriminate|exact IH].
Qed.
Lemma different c end_ : c<end_ -> Nat.eqb end_ c=false.
Proof.
 intro L. destruct (Nat.eqb end_ c) eqn:E;[|reflexivity]. apply eqb_true in E. subst.
 apply le_bool in L. change (Nat.ltb c c=true) in L. now rewrite never_self in L.
Qed.
Lemma misaligned c d n : forall m post,c<d -> n<m ->
 stripStart (copies n c++[d]) (copies m c++post)=None.
Proof.
 induction n;intros [|m] post L N;try solve [inversion N];
 cbn [copies app stripStart];try (rewrite (different _ _ L);reflexivity);
 rewrite self_equal;apply IHn;[assumption|apply le_S_n,N].
Qed.
Lemma cannot_start c d n : forall a more tail,c<d -> tally c a<n -> n<=more ->
 (a=[] -> n<more) ->
 stripStart (copies n c++[d]) (a++copies more c++tail)=None.
Proof.
 induction n;intros a more tail L N B G;[inversion N|].
 destruct a as [|x a];[apply misaligned;[exact L|apply G;reflexivity]|].
 cbn [copies app stripStart]. unfold tally in N. cbn [countIf] in N.
 destruct (Nat.eqb c x);[|reflexivity].
 apply IHn;[exact L|apply le_S_n,N|exact (trans (le_S n n (le_n n)) B)|intros;exact B].
Qed.
Theorem first_reserved c d count a tail :
 c<d -> tally c a<=count ->
 findText (make c d count) (a++make c d count++tail)=Some (length a).
Proof.
 intros L. induction a as [|x a IH];intro T.
 - set (m:=make c d count). assert (F:starts m (m++tail)=true) by
     (unfold starts;rewrite consume_prefix;reflexivity).
   destruct m as [|j ms] eqn:E;[unfold m,make in E;discriminate|]. cbn [app] in F. cbn [app findText]. rewrite F. reflexivity.
 - assert (H:tally c a<=count).
   { unfold tally in *. cbn [countIf] in T. destruct (Nat.eqb c x);[|exact T].
     exact (trans (le_S _ _ (le_n _)) T). }
   assert (F:starts (make c d count) ((x::a)++make c d count++tail)=false).
   { unfold starts,make. rewrite <-app_assoc.
     rewrite (cannot_start c d (S count) (x::a) (S count) ([d]++tail)
       L (le_n_S _ _ T) (le_n _) ltac:(discriminate)). reflexivity. }
   change ((if starts (make c d count) ((x::a)++make c d count++tail) then Some 0
      else bump 1 (findText (make c d count) (a++make c d count++tail)))=Some (S (length a))).
   now rewrite F,IH.
Qed.
Definition budget raw decoded (entity:bool):=raw++if entity then decoded else ([]:Text).
Definition within (source current:Text):=forall c,tally c current<=tally c source.
Theorem fresh base n raw decoded entity current tail :
 within (budget raw decoded entity) current ->
 let token:=reserve base n raw decoded entity in
 findText token (current++token++tail)=Some (length current).
Proof.
 intro B. unfold reserve. cbn zeta. fold (budget raw decoded entity).
 destruct (andb _ _) eqn:G.
 - apply andb_iff in G as [A E]. destruct entity;[discriminate|].
   destruct (any _ _) eqn:D;[discriminate|]. apply first_reserved.
   + rewrite <-plus_n_Sm. apply le_n_S,plus_left.
   + specialize (B base). unfold budget in B. rewrite append_nil,(empty_count _ _ D) in B. exact B.
 - apply first_reserved;[apply chosen_end|apply B].
Qed.
Theorem absent c d count a :
 tally c a<=count -> findText (make c d count) a=None.
Proof.
 induction a as [|x a IH];intro T;[reflexivity|].
 assert (H:stripStart (make c d count) (x::a)=None).
 { clear IH. unfold make,tally in *. revert T. generalize (x::a). clear x a.
   induction count;intros [|y s] U;try reflexivity;cbn [copies app stripStart countIf] in *;
   destruct (Nat.eqb c y);try reflexivity;[inversion U|apply IHcount,le_S_n,U]. }
 cbn [findText]. unfold starts at 1. rewrite H,IH;[reflexivity|].
 unfold tally in *. cbn [countIf] in T. destruct (Nat.eqb c x);[|exact T].
 exact (trans (le_S _ _ (le_n _)) T).
Qed.
Print Assumptions first_reserved.
Print Assumptions fresh.
Print Assumptions absent.
