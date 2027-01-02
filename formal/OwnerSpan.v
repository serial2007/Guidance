(* QTextDocument::findBlock at both ends of a write. The marker
   preceding the first displayed unit is retained in the typed tape. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations NativeEdit Rendering StringEditor Rank Balance
 Selection Restriction Damage FragmentState.
Require ScopeBoundaries QtSlices RowIntervals SparseReplay Bridge.

Fixpoint locate base pos rows:option (nat*nat):=
 match rows with
 | []=>None
 | b::t=>let last:=base+length (letters b) in
   if Nat.leb pos last then Some (base,last) else locate (S last) pos t end.
Lemma push b t:
 length (tape (b::t))=S (length (letters b))+length (tape t).
Proof.
 cbn [tape length Nat.add]. now rewrite length_app,ScopeBoundaries.map_length.
Qed.
Lemma last_rows rows:forall base end_ z,
 locate base z rows=Some (end_,z) ->
 exists middle suffix,rows=middle++suffix /\ base+length (tape middle)=S z.
Proof.
 induction rows as [|b t IH];intros base end_ z Q;[discriminate|].
 cbn [locate] in Q. destruct (Nat.leb _ _) eqn:E.
 - injection Q as <- <-. exists [b],t. split;[reflexivity|].
   rewrite push. cbn [tape length]. rewrite <-plus_n_O,<-plus_n_Sm. reflexivity.
 - destruct (IH _ _ _ Q) as [m [r [-> L]]]. exists (b::m),r.
   split;[reflexivity|]. rewrite push,assoc,<-plus_n_Sm. exact L.
Qed.
Lemma segments rows:forall base a z h l,
 a<=z -> locate base a rows=Some (a,h) ->locate base z rows=Some (l,z)->
 exists prior middle suffix,rows=prior++middle++suffix /\
   base+length (tape prior)=a /\ a+length (tape middle)=S z.
Proof.
 induction rows as [|b t IH];intros base a z h l A L R;[discriminate|].
 cbn [locate] in L. destruct (Nat.leb a _) eqn:E.
 - injection L as -> _. destruct (last_rows _ _ _ _ R) as [m [r [T U]]].
   exists [],m,r. split;[exact T|]. split;[now rewrite <-plus_n_O|exact U].
 - cbn [locate] in R. destruct (Nat.leb z _) eqn:Q.
   + exfalso. apply le_bool in Q. rewrite (proj1 (le_bool _ _) (trans A Q)) in E. discriminate.
   + destruct (IH _ _ _ _ _ A L R) as [p [m [r [T [X Y]]]]].
     exists (b::p),m,r. split;[now rewrite T|]. split;[|exact Y].
     rewrite push,assoc,<-plus_n_Sm. exact X.
Qed.

Lemma join l r:tape (l++r)=tape l++tape r.
Proof.
 induction l;[reflexivity|]. cbn [app tape]. rewrite IHl,app_assoc. reflexivity.
Qed.
Definition exact rows a z :=
 exists prior middle suffix,rows=prior++middle++suffix /\
 length (tape prior)=a /\ length (tape middle)=S (z-a) /\
 firstn (S (z-a)) (skipn a (tape rows))=tape middle.
Theorem whole rows a z h l:
 a<=z ->locate 0 a rows=Some (a,h) ->locate 0 z rows=Some (l,z) ->exact rows a z.
Proof.
 intros A P Q. destruct (segments _ _ _ _ _ _ A P Q) as [p [m [r [R [X Y]]]]].
 exists p,m,r. split;[exact R|]. split;[exact X|].
 assert (H:length (tape m)=S (z-a)).
 { assert (L:a+S (z-a)=S z) by (rewrite <-plus_n_Sm,(SparseReplay.count_gap A);reflexivity).
   rewrite <-L in Y. revert Y. generalize (S (z-a)). intros n.
   clear. induction a;[auto|]. cbn [Nat.add]. intro E. injection E. exact IHa. }
 split;[exact H|]. rewrite R, !join. cbn [Nat.add] in X.
 rewrite <-H. rewrite <-X. rewrite (proj2 (RowIntervals.keep_rows _ _)). apply RowIntervals.keep_rows.
Qed.
