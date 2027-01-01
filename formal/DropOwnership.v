(* The drag source is still live while the insertion is proposed. The
   native operation inserts first. The InputRange plan describes the
   same result in deletion-first coordinates. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor Rank Balance Bridge NativeEdit
 Kernel Selection Restriction InputMethod IMEProgram DropKernel DropProgram.
Set Implicit Arguments.

Lemma nonzero a n : 0<n -> a<a+n.
Proof. intro N. apply (plus_both (le_n a)) in N. now rewrite <-plus_n_Sm,<-plus_n_O in N. Qed.
Lemma nonempty {A} (s:list A) : s<>[] -> 0<length s.
Proof. destruct s;[contradiction|intros;apply le_n_S,le_0_n]. Qed.
Lemma admitted limit size a z pos out :
 size<=limit -> a<z -> z<=size -> pos<=size -> (pos<a \/ z<pos) ->
 signedOffset a (shift a z pos) out -> out<=size-(z-a) ->
 movePlan limit size a z pos=Some (plan a (z-a) out 0).
Proof.
 intros S A Z B Outside D L. unfold movePlan,outside.
 assert (E:orb (Nat.ltb pos a) (Nat.ltb z pos)=true).
 { destruct Outside as [H|H];apply le_bool in H;unfold Nat.ltb;
   rewrite H;[reflexivity|now destruct (Nat.leb (Datatypes.S pos) a)]. }
 assert (R:a<=z) by (eapply trans;[|exact A];apply le_S,le_n).
 apply le_bool in B,R,Z. apply le_bool in A. unfold Nat.ltb at 1. rewrite A,B,E.
 apply admissible;[exact S|].
 unfold consent,boundsBySize,lowerEdge,upperEdge. cbn [anchor focus start deleted target erased].
 rewrite R,Z,<-!plus_n_O. split;[reflexivity|]. split;[reflexivity|]. split;[exact D|].
 split;[exact L|].
 assert (K:Nat.leb (z-a) size=true).
 { apply le_bool. apply (trans (decrease z a)). now apply le_bool. }
 replace (size-(z-a)-0) with (size-(z-a)) by (now destruct (size-(z-a))).
 rewrite comm,split_order by exact K. exact S.
Qed.
Lemma count_insert left right value :
 length (splice (left++right) (length left) 0 value)=length (left++right)+length value.
Proof.
 rewrite empty_owner,!length_app. rewrite (comm (length value)),assoc. reflexivity.
Qed.
Lemma ack_growth n k p : 0<k -> inserted n (n+k) p (p+k)=true.
Proof.
 intro H. pose proof (nonzero n H) as K. unfold inserted,Nat.ltb. apply le_bool in K.
 now rewrite !le_plus,K,!sub_plus,self_equal.
Qed.
Lemma equal_value s : Operations.same s s=true.
Proof. induction s;[reflexivity|]. cbn. now rewrite self_equal,IHs. Qed.
Theorem earlier_move (l gap v r:Text) :
 gap<>[] -> v<>[] ->
 let old:=l++gap++v++r in let a:=length (l++gap) in let z:=a+length v in
 let p:=length l in let after:=l++v++gap++r in
 finish old a z p v (p+length v)=(true,after) /\
 replaceBoth old (plan a (length v) p 0) v=after /\
 forall lim,length old<=lim ->
 movePlan lim (length old) a z p=Some (plan a (length v) p 0).
Proof.
 intros G V old a z p after.
 assert (L:p<a) by (unfold p,a;rewrite length_app;apply nonzero,nonempty,G).
 assert (Q:a<z) by (apply nonzero,nonempty,V).
 assert (R:z<=length old) by (unfold z,old,a;rewrite !length_app,!assoc;apply plus_left).
 assert (T:Nat.ltb p a=true) by now apply le_bool.
 split.
 - unfold finish. change (length (splice old p 0 v)) with (length (splice (l++gap++v++r) (length l) 0 v)).
   rewrite count_insert. fold old. rewrite (@ack_growth (length old) _ p (nonempty V)).
   assert (E:selected old a (z-a)=v).
   { unfold z. rewrite sub_plus. unfold old,a. rewrite (app_assoc l gap). apply copy_exact. }
   rewrite E,equal_value. unfold moved,z. rewrite T,sub_plus. f_equal.
   unfold p,old,a,after. rewrite empty_owner, length_app,<-assoc,(comm (length gap) (length v)),assoc.
   rewrite (app_assoc v gap),(app_assoc l (v++gap)).
   rewrite <-assoc,<-!length_app,write_exact. cbn. now rewrite <-!app_assoc.
 - split.
   + exact (left_grants l [] gap v r v).
   + intros lim H. replace (length v) with (z-a) by (unfold z;apply sub_plus).
     apply admitted;try assumption.
     * eapply trans;[|exact R]. eapply trans;[|exact Q]. apply le_S. exact (le_S_n _ _ (le_S _ _ L)).
     * now left.
     * unfold shift. rewrite T. apply split_order,le_bool. now apply le_S_n,le_S.
     * apply removeRoom. unfold z. rewrite sub_plus.
       eapply trans;[|exact R]. apply plus_both;[now apply le_S_n,le_S|apply le_n].
Qed.
Theorem later_move (l gap v r:Text) :
 gap<>[] -> v<>[] ->
 let old:=l++v++gap++r in let a:=length l in let z:=a+length v in
 let p:=length (l++v++gap) in let after:=l++gap++v++r in
 finish old a z p v (p+length v)=(true,after) /\
 replaceBoth old (plan a (length v) (length (l++gap)) 0) v=after /\
 forall lim,length old<=lim ->
 movePlan lim (length old) a z p=Some (plan a (length v) (length (l++gap)) 0).
Proof.
 intros G V old a z p after.
 assert (Q:a<z) by (apply nonzero,nonempty,V).
 assert (E:p=z+length gap) by (unfold p,z,a;rewrite !length_app,assoc;reflexivity).
 assert (L:z<p) by (rewrite E;apply nonzero,nonempty,G).
 assert (R:p<=length old) by (unfold old,p;rewrite !app_assoc, (length_app ((l++v)++gap) r);apply plus_left).
 assert (F:Nat.ltb p a=false).
 { apply less_false,le_bool. exact (trans (le_S_n _ _ (le_S _ _ Q)) (le_S_n _ _ (le_S _ _ L))). }
 assert (J:old=(l++v++gap)++r) by (unfold old;now rewrite <-!app_assoc).
 split.
 - unfold finish. assert (A:length (splice old p 0 v)=length old+length v).
   { rewrite J. apply count_insert. }
   rewrite A,(@ack_growth _ _ p (nonempty V)).
   assert (S:selected old a (z-a)=v) by (unfold z;rewrite sub_plus;apply copy_exact).
   rewrite S,equal_value. unfold moved. rewrite F. f_equal.
   unfold z. rewrite sub_plus,J. unfold p,a,after.
   rewrite empty_owner,<-!app_assoc,write_exact. reflexivity.
 - split.
   + exact (right_grants l v gap [] r v).
   + intros lim H. replace (length v) with (z-a) by (unfold z;apply sub_plus).
     apply admitted;try assumption.
     * exact (trans (le_S_n _ _ (le_S _ _ L)) R).
     * now right.
     * unfold shift. rewrite F,E,sub_plus,length_app. reflexivity.
     * apply removeRoom. unfold z. rewrite sub_plus,length_app.
       rewrite <-assoc,(comm (length gap)),assoc.
       change (z+length gap<=length old). rewrite <-E. exact R.
Qed.
Theorem refused_copy earlier later start stop delivered :
 let old:=earlier++later in let at_:=length earlier in
 Operations.same delivered (selected old start (stop-start))=false ->
 delivered<>[] ->
 finish old start stop at_ delivered (at_+length delivered)=(false,old).
Proof.
 intros old at_ H N. unfold finish. rewrite H.
 assert (A:length (splice old at_ 0 delivered)=length old+length delivered) by apply count_insert.
 rewrite A,(@ack_growth _ _ at_ (nonempty N)). f_equal. unfold old,at_.
 rewrite empty_owner,write_exact. reflexivity.
Qed.
Theorem drop_acknowledged p pos n k alive attached grew :
 acknowledge alive attached (receipt p pos n k) grew=true ->
 alive=true /\ attached=true /\ grew=true /\ pos<=p /\ p<=pos+n /\ n<k.
Proof.
 unfold acknowledge,receipt,Nat.ltb. intro H.
 repeat match goal with H:andb _ _=true|-_=>apply Damage.andb_iff in H as [? ?] end.
 repeat match goal with H:Nat.leb _ _=true|-_=>apply le_bool in H end.
 repeat split;try assumption.
 rewrite <- (@split_order pos p (proj1 (le_bool pos p) ltac:(assumption))).
 now apply plus_both.
Qed.
Print Assumptions earlier_move.
Print Assumptions later_move.
Print Assumptions refused_copy.
Print Assumptions drop_acknowledged.
