(* A split composition can report a change in the apparent "hole"
   between the deletion and the relative replacement. Model both IME
   directions. The central units below are deliberately NOT assumed
   unchanged. Their stable islands retain their individual origins. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Rank Balance Restriction Operations NativeEdit StringEditor InputMethod
 IMEProgram PlanProgram QtSlices QtCollateral DeliveryProgram.
Set Implicit Arguments.

Definition observeMiddle (s view:Text) p added :=
 let count:=InputMethod.kept p in
 let inserted:=added-count in
 let value:=selected view (target p) inserted in
 let next:=replaceBoth s p value in
 if Nat.ltb (start p) (target p)
 then observe s view next (start p+deleted p) (start p) count
 else observe s view next (target p+erased p) (target p+inserted) count.

Lemma payload_left prefix removed old selected_ suffix now value :
 length old=length now ->
 let p:=plan (length (prefix++removed++old)) (length selected_) (length prefix) (length removed) in
 let source:=prefix++removed++old++selected_++suffix in
 let visible:=prefix++value++now++suffix in
 let next:=replaceBoth source p (selected visible (target p) (length value)) in
 observe source visible next (target p+erased p) (target p+length value) (length old)=visible.
Proof.
 intros H p source visible next.
 assert (R:selected visible (target p) (length value)=value) by (apply copy_exact).
 unfold next. rewrite R. unfold source,p,visible. rewrite left_grants.
 unfold observe. cbn [target erased].
 rewrite at_middle. rewrite !(app_assoc prefix value).
 rewrite <-length_app.
 assert (Q:selected ((prefix++value)++now++suffix) (length (prefix++value)) (length old)=now)
   by (rewrite H;apply copy_exact).
 rewrite Q. rewrite apply_exact by assumption. reflexivity.
Qed.

Lemma payload_right prefix selected_ old removed suffix now value :
 length old=length now ->
 let p:=plan (length prefix) (length selected_) (length (prefix++old)) (length removed) in
 let source:=prefix++selected_++old++removed++suffix in
 let visible:=prefix++now++value++suffix in
 let next:=replaceBoth source p (selected visible (target p) (length value)) in
 observe source visible next (start p+deleted p) (start p) (length old)=visible.
Proof.
 intros H p source visible next.
 assert (R:selected visible (target p) (length value)=value).
 { unfold visible,p. cbn [target]. rewrite length_app,H,<-length_app,(app_assoc prefix now).
   apply copy_exact. }
 unfold next. rewrite R. unfold source,p,visible. rewrite right_grants.
 unfold observe. cbn [start deleted]. rewrite at_middle.
 assert (Q:selected (prefix++now++value++suffix) (length prefix) (length old)=now)
   by (rewrite H;apply copy_exact).
 rewrite Q. now apply apply_exact.
Qed.

Lemma left_distance pre erased middle cut :
 0<middle -> 0<cut ->
 let p:=plan (pre+(erased+middle)) cut pre erased in
 InputMethod.kept p=middle /\ Nat.ltb (start p) (target p)=false.
Proof.
 intros M D p. unfold p,InputMethod.kept,firstCut,endCut,lowerEdge,upperEdge.
 cbn [deleted start target IMEProgram.erased]. destruct cut;[inversion D|].
 assert (L:Nat.leb (pre+(erased+middle)) pre=false).
 { apply GridHistory.outside_bound. rewrite assoc.
   apply (trans (b:=S (pre+erased)));[apply le_n_S,plus_left|].
   rewrite (comm (pre+erased) middle). destruct middle;[inversion M|].
   apply le_n_S. rewrite (comm middle). apply plus_left. }
 assert (R:Nat.leb (pre+erased+middle) (pre+erased)=false).
 { apply GridHistory.outside_bound. rewrite (comm (pre+erased) middle). destruct middle;[inversion M|].
   apply le_n_S. rewrite (comm middle). apply plus_left. }
 rewrite L,assoc,R. cbn [Nat.eqb]. rewrite <-!assoc,sub_plus,assoc,cancel_end,sub_plus.
 split;[reflexivity|apply less_false,le_plus].
Qed.
Lemma right_distance pre cut middle erased :
 0<middle -> 0<cut ->
 let p:=plan pre cut (pre+middle) erased in
 InputMethod.kept p=middle /\ Nat.ltb (start p) (target p)=true.
Proof.
 intros M D p. unfold p,InputMethod.kept,firstCut,endCut,lowerEdge,upperEdge.
 cbn [deleted start target IMEProgram.erased]. destruct cut;[inversion D|].
 cbn [Nat.eqb]. rewrite <-!assoc,!le_plus. cbn [Nat.eqb]. rewrite <-assoc,sub_plus,!cancel_end. split;[reflexivity|].
 apply le_bool. rewrite comm. destruct middle;[inversion M|].
 apply le_n_S. rewrite comm. apply plus_left.
Qed.

Theorem left_replacement pre erased middle cut rest fresh v :
 length middle=length fresh ->
 let p:=plan (length (pre++erased++middle)) (length cut) (length pre) (length erased) in
 0<length middle -> 0<length cut ->
 observeMiddle (pre++erased++middle++cut++rest) (pre++v++fresh++rest)
   p (length middle+length v)=pre++v++fresh++rest.
Proof.
 intros H p M D. destruct (@left_distance (length pre) (length erased) (length middle) (length cut) M D) as [K L].
 unfold p,observeMiddle. rewrite !length_app,K,L,sub_plus.
 rewrite <-(length_app erased middle),<-(length_app pre (erased++middle)).
 exact (payload_left pre erased middle cut rest fresh v H).
Qed.
Theorem right_replacement pre cut middle erased rest fresh v :
 length middle=length fresh ->
 let p:=plan (length pre) (length cut) (length (pre++middle)) (length erased) in
 0<length middle -> 0<length cut ->
 observeMiddle (pre++cut++middle++erased++rest) (pre++fresh++v++rest)
   p (length middle+length v)=pre++fresh++v++rest.
Proof.
 intros H p M D. destruct (@right_distance (length pre) (length cut) (length middle) (length erased) M D) as [K L].
 unfold p,observeMiddle. rewrite !length_app,K,L,sub_plus.
 rewrite <-(length_app pre middle).
 exact (payload_right pre cut middle erased rest fresh v H).
Qed.
Print Assumptions left_replacement.
Print Assumptions right_replacement.
