(* Flatten individual occurrences, not Qt fragments. Distinct slots are
   still distinct after two identical images have coalesced. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Rendering Operations StringEditor NativeEdit Rank Balance
 Restriction Bridge Selection Damage ScopeBoundaries ObjectRuns.
Set Implicit Arguments.
Lemma repeat_join {A} (x:A) a b : repeat x (a+b)=repeat x a++repeat x b.
Proof. induction a;[reflexivity|]. cbn [Nat.add repeat app]. now rewrite IHa. Qed.
Lemma entries_join a b v:forall p,entries p (a+b) v=entries p a v++entries (p+a) b v.
Proof.
 induction a;intro p;[now rewrite <-plus_n_O|].
 cbn [Nat.add entries app]. rewrite IHa,<-plus_n_Sm. reflexivity.
Qed.
Lemma split_here name v a b tail p :
 record p (fragment name v (a+b)::tail)=
 record p (fragment name v a::fragment name v b::tail).
Proof.
 cbn [record meta count]. rewrite assoc. destruct v;[|reflexivity].
 now rewrite entries_join,app_assoc.
Qed.
Theorem immutable_occurrences pre name v a b tail :
 let left:=pre++fragment name v (a+b)::tail in
 let right:=pre++fragment name v a::fragment name v b::tail in
 flat_map (names false) left=flat_map (names false) right /\
 forall p,record p left=record p right.
Proof.
 cbn zeta. induction pre as [|h t [A B]].
 - split;[|apply split_here]. destruct v;cbn [app flat_map names bits meta count];[now rewrite repeat_join,app_assoc|reflexivity].
 - cbn [app flat_map record]. rewrite A. split;[reflexivity|]. intro p. now rewrite B.
Qed.
Definition expanded fs:=flat_map (fun f=>repeat (meta f) (count f)) fs.
Fixpoint ungrouped base (xs:list (option Object)) :=
 match xs with []=>[]
 | None::rest=>ungrouped (S base) rest
 | Some v::rest=>(base,v)::ungrouped (S base) rest end.
Lemma emit_chunk n v t: forall p,ungrouped p (repeat v n++t)=
 (match v with None=>[]|Some x=>entries p n x end)++ungrouped (p+n) t.
Proof.
 induction n;intro p.
 - rewrite <-plus_n_O. now destruct v.
 - cbn [repeat app]. destruct v;cbn [ungrouped entries app];rewrite IHn,<-plus_n_Sm;reflexivity.
Qed.
Theorem actual_ranks fs : forall p,record p fs=ungrouped p (expanded fs).
Proof.
 induction fs as [|[s v k] t IH];intro p;[reflexivity|].
 change (expanded (fragment s v k::t)) with (repeat v k++expanded t).
 rewrite emit_chunk. cbn [record count meta]. now rewrite IH;destruct v.
Qed.
Lemma before i xs : forall p,i<p -> claims i (ungrouped p xs)=0.
Proof.
 induction xs as [|[o|] t IH];intros p H;[reflexivity| |];cbn [ungrouped claims].
 - destruct (Nat.eqb p i) eqn:E;[apply eqb_true in E;subst;exfalso;exact (no_cycle H)|].
   exact (IH _ (le_S _ _ H)).
 - exact (IH _ (le_S _ _ H)).
Qed.
Lemma occurrence l v r:forall p,
 claims (p+length l) (ungrouped p (l++Some v::r))=1.
Proof.
 induction l as [|[x|] t IH];intro p.
 - rewrite <-plus_n_O. cbn [app ungrouped claims]. rewrite self_equal,before by apply le_n. reflexivity.
 - cbn [app ungrouped claims length]. rewrite <-plus_n_Sm.
   destruct (Nat.eqb _ _) eqn:E.
   + apply eqb_true in E. exfalso. apply (@no_cycle p).
     rewrite E at 2. apply le_n_S,plus_left.
   + exact (IH (S p)).
 - cbn [app ungrouped length]. rewrite <-plus_n_Sm. exact (IH (S p)).
Qed.
Theorem actual_slot fs l v r :
 expanded fs=l++Some v::r ->
 selectObject (record 0 fs) (Some (length l)) (length (expanded fs)) true true=
 Some (length l,S (length l)).
Proof.
 intros E. unfold selectObject. rewrite actual_ranks,E.
 pose proof (occurrence l v r 0) as T. cbn [Nat.add] in T. rewrite T. rewrite length_app. cbn [length].
 assert (L:length l<length l+S (length r)) by (rewrite <-plus_n_Sm;apply le_n_S,plus_left).
 apply le_bool in L. unfold Nat.ltb. now rewrite L.
Qed.
Lemma append_claims i a b:claims i (a++b)=claims i a+claims i b.
Proof. induction a as [|[k v] t IH];[reflexivity|]. cbn [app claims]. now rewrite IH,assoc. Qed.
Theorem conflict i a b c x y size obj pic:
 selectObject (a++(i,x)::b++(i,y)::c) (Some i) size obj pic=None.
Proof.
 unfold selectObject. rewrite append_claims. cbn [claims]. rewrite append_claims.
 cbn [claims]. rewrite self_equal. cbn [Nat.add]. rewrite <-!plus_n_Sm.
 destruct (Nat.ltb _ _);reflexivity.
Qed.
Print Assumptions immutable_occurrences.
Print Assumptions actual_slot.
Print Assumptions conflict.
