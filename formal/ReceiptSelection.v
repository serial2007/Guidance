(* The plan is produced from the old line index, Qt geometry, and retained
   occurrences. An export callback has no authority over this computation. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Native NativeEdit Operations Rendering StringEditor
 Selection Restriction Rank Balance Damage Origins BlockWriteProgram EditedProgram
 EditedBlocks ReceiptProgram.

(* First row whose upper endpoint reaches the query. A preceding row
   contributes neither a grant nor an alternative interpretation. *)
Inductive firstHit (p:nat) : list SourceLine -> SourceLine -> Prop :=
| hitHere h t : bodyStart h<=p -> p<=bodyEnd h -> firstHit p (h::t) h
| hitLater h t u : bodyEnd h<p -> firstHit p t u -> firstHit p (h::t) u.

(* This proposition contains no result interval. The replacement owns
   a complete, nonempty old paragraph, with at most one visible LF
   absorbed at its start. Its two new edges may be distinct tables. *)
Definition replacesLine v a z p q line :=
 let start:=if Nat.eqb (get (baseline v) a) LF then a+1 else a in
 a<z /\ 2<=q-p /\ get (visible v) p=openFrame /\ get (visible v) (q-1)=closeFrame /\
 firstHit start (lines v) line /\ fenced line=false /\ start<z /\
 bodyStart line=start /\ bodyEnd line=z /\
 exists l h, tableAt v (p+1)=Some l /\ tableAt v (q-1)=Some h /\
             gridFirst l=p+1 /\ gridLast h=q-1 /\ rooted l=true /\ rooted h=true.

Lemma split_or x y : orb x y=false -> x=false /\ y=false.
Proof. destruct x,y;intuition discriminate. Qed.

(* Gap coordinates come solely from positions in the input run stream.
   Include the terminal gap even when all visible glyphs were erased. *)
Fixpoint isGap (v:View) (rs:list (Retained*bool)) x y a z p q : Prop :=
 match rs with
 | []=>a=x /\ z=length (baseline v) /\ p=y /\ q=covered v
 | (r,_)::tail=>
    (a=x /\ z=original r /\ p=y /\ q=destination r) \/
    isGap v tail (original r+width r) (destination r+width r) a z p q
 end.
Fixpoint member {A:Type} (b:A) (stack:list A) :=
 match stack with []=>False | h::t=>b=h \/ member b t end.
Definition matches b a z p q :=
 (a<z \/ p<q) /\ oldStart b<=a /\ a<=z /\ z<=oldEnd b /\
 newStart b<=p /\ p<=q /\ q<=newEnd b.
Definition accounts v b a z p q :=
 matches b a z p q /\ selectOwner v a z p q=Some b.
Definition origin v rs x y b := exists a z p q, isGap v rs x y a z p q /\ accounts v b a z p q.
Fixpoint increasing size stack :=
 match stack with
 | []=>True
 | b::tail=>highWater tail<=fst (extent b) /\ fst (extent b)<snd (extent b) /\
           snd (extent b)<=size /\ increasing size tail
 end.

Lemma add_provenance v size prev a z p q next :
 increasing size prev -> addGap v size prev a z p q=Some next ->
 increasing size next /\
 (forall b, member b next -> member b prev \/ accounts v b a z p q).
Proof.
 intros P. unfold addGap.
 destruct (descending _ _ _ _);[discriminate|].
 destruct (edited _ _ _ _) eqn:E;cbn [negb].
 2: intro H;injection H as H;subst next;auto.
 destruct (coveredByLast _ _ _ _ _).
 { intro H;injection H as H;subst next;auto. }
 destruct (selectOwner _ _ _ _ _) as [c|] eqn:O;[|discriminate].
 destruct (covers _ _ _ _ _) eqn:C;[|discriminate].
 destruct (BlockWriteProgram.ordered _ _ _ _) eqn:A;[|discriminate].
 intro H. injection H as H. subst next. split.
 - unfold BlockWriteProgram.ordered in A. apply andb_iff in A as [A L].
   apply andb_iff in A as [X Y]. cbn [increasing].
   repeat split;try apply le_bool;assumption.
 - intros b [->|B];[right|now left]. split;[|exact O].
   unfold matches. apply receipt_inside. rewrite E. exact C.
Qed.

Lemma origins v size rs : forall x y prev final,
 increasing size prev ->
 collect v size rs x y prev=Some final ->
 increasing size final /\
 (forall b, member b final -> member b prev \/ origin v rs x y b).
Proof.
 induction rs as [|[r tag] tail IH];intros x y prev final P C.
 - destruct (add_provenance _ _ _ _ _ _ _ _ P C) as [I A]. split;[exact I|].
   intros b H. destruct (A b H) as [B|B];[now left|right].
   exists x,(length (baseline v)),y,(covered v). split;[repeat split|exact B].
 - cbn [collect] in C. destruct tag;[discriminate|].
   destruct (addGap _ _ _ _ _ _ _) as [step|] eqn:G;[|discriminate].
   destruct (add_provenance _ _ _ _ _ _ _ _ P G) as [I A].
   destruct (IH _ _ _ _ I C) as [J T]. split;[exact J|].
   intros b H. destruct (T b H) as [B|[a [z [p [q [B N]]]]]].
   + destruct (A b B) as [U|U];[now left|right].
     exists x,(original r),y,(destination r). split;[left;repeat split|exact U].
   + right. exists a,z,p,q. split;[now right|exact N].
Qed.
Lemma member_append {A} (b:A) l r :
 member b (l++r) <-> member b l \/ member b r.
Proof. induction l;cbn [app member];tauto. Qed.
Lemma reversed_members b s : member b (unstack s) <-> member b s.
Proof.
 induction s;[split;auto|]. cbn [unstack]. pose proof (member_append b (unstack s) [a]).
 cbn [member] in *. tauto.
Qed.
Theorem plan_provenance v n attached negative plan :
 makePlan v n attached negative=Some plan ->
 attached=true /\ negative=false /\ covered v=length (visible v) /\
 (exists stack, increasing n stack /\ plan=unstack stack /\ stack<>[]) /\
 forall b, member b plan -> origin v (retained v) 0 0 b.
Proof.
 unfold makePlan,disabled. destruct attached,negative;try discriminate.
 destruct (Nat.eqb _ _) eqn:E;[|discriminate]. apply eqb_true in E.
 destruct (collect _ _ _ _ _ _) as [[|b s]|] eqn:C;try discriminate.
 intro H. injection H as H. subst plan.
 destruct (origins v n (retained v) 0 0 [] (b::s) I C) as [J T].
 split;[reflexivity|]. split;[reflexivity|]. split;[exact E|]. split.
 - exists (b::s). split;[exact J|]. split;[reflexivity|discriminate].
 - intros u B. apply (proj1 (reversed_members u (b::s))) in B. destruct (T u B) as [F|F];[contradiction|exact F].
Qed.

(* Conversely no real receipt can be dropped. Multiple changes to a single
   cell or different cells of one grid may use the same owner. *)
Lemma gap_coverage v size prev a z p q next :
 addGap v size prev a z p q=Some next ->
 (forall u,member u prev -> member u next) /\
 (a<z \/ p<q -> exists b, member b next /\ matches b a z p q).
Proof.
 unfold addGap. destruct (descending _ _ _ _);[discriminate|].
 destruct (edited a z p q) eqn:E;cbn [negb].
 2: { intro H. injection H as H. subst next. split;[auto|].
      unfold edited, Nat.ltb in E. apply split_or in E as [X Y].
      intros [K|K];apply le_bool in K;congruence. }
 destruct (coveredByLast _ _ _ _ _) eqn:C.
 - intro H. injection H as H. subst next. split;[auto|].
   destruct prev as [|b t];[discriminate|].
   intro. exists b. split;[now left|]. unfold matches. apply receipt_inside. rewrite E. exact C.
 - destruct (selectOwner _ _ _ _ _) as [b|];[|discriminate].
   destruct (covers _ _ _ _ _) eqn:X;[|discriminate].
   destruct (BlockWriteProgram.ordered _ _ _ _);[|discriminate].
   intro H. injection H as H. subst next. split;[intros;now right|].
   intro. exists b. split;[now left|]. unfold matches. apply receipt_inside. rewrite E. exact X.
Qed.

Lemma all_gaps v size rs : forall x y prev final,
 collect v size rs x y prev=Some final ->
 (forall u, member u prev -> member u final) /\
 (forall a z p q, isGap v rs x y a z p q ->
    a<z \/ p<q -> exists b, member b final /\ matches b a z p q).
Proof.
 induction rs as [|[r tag] rest IH];intros x y prev final H.
 - destruct (gap_coverage _ _ _ _ _ _ _ _ H) as [M C].
   split;[exact M|intros a z p q [-> [-> [-> ->]]];exact C].
 - cbn [collect] in H. destruct tag;[discriminate|].
   destruct (addGap _ _ _ _ _ _ _) as [next|] eqn:G;[|discriminate].
   destruct (gap_coverage _ _ _ _ _ _ _ _ G) as [M C].
   destruct (IH _ _ _ _ H) as [N F]. split;[auto|].
   intros a z p q [[-> [-> [-> ->]]]|J] K.
   + destruct (C K) as [b [B T]]. exists b. auto.
   + exact (F a z p q J K).
Qed.
Theorem covers_all v size attached negative bs a z p q :
 makePlan v size attached negative=Some bs ->
 isGap v (retained v) 0 0 a z p q -> a<z \/ p<q ->
 exists b, member b bs /\ matches b a z p q.
Proof.
 unfold makePlan. destruct (disabled _ _ _);[discriminate|].
 destruct (collect _ _ _ _ _ _) as [[|h t]|] eqn:C;try discriminate.
 intros E G N. injection E as E. subst.
 destruct ((proj2 (all_gaps _ _ _ _ _ _ _ C)) _ _ _ _ G N) as [b [M A]].
 exists b. split;[apply (proj2 (reversed_members b (h::t))),M|exact A].
Qed.
