(* The body index changes the spelling of frame boundaries. That
   projection commutes with capture, selection and replacement. It is
   deliberately one-way: an LF in the index cannot distinguish a frame
   edge from an authored paragraph separator. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Native NativeEdit Rendering StringEditor Rank
  Balance Restriction QtSliceProgram QtSlices NotificationFrame
  QtCalls SignalHistory.
Set Implicit Arguments.

Definition bodyUnit p := normalize p 0 true false.
Definition body p := map (bodyUnit p).
Lemma after_content p c : bodyUnit p (unitAt p c)=bodyUnit p c.
Proof.
 unfold bodyUnit,unitAt,normalize.
 cbn [andb]. destruct (Nat.eqb c p) eqn:E;[|now rewrite E].
 destruct (Nat.eqb LF p);reflexivity.
Qed.
Lemma project_content p s : body p (map (unitAt p) s)=body p s.
Proof.
 induction s;[reflexivity|]. unfold body in *. cbn [map]. now rewrite after_content,IHs.
Qed.
Lemma positions p s : length (body p s)=length s.
Proof. unfold body. induction s;cbn;congruence. Qed.
Lemma project_selected p s at_ n :
 body p (selected s at_ n)=selected (body p s) at_ n.
Proof. unfold body,selected. now rewrite mapped_take,mapped_drop. Qed.
Theorem same_slice p bs at_ n :
 at_+n<=length (wire bs)-1 ->
 body p (boundedRead p bs at_ n)=
 selected (body p (firstn (length (wire bs)-1) (wire bs))) at_ n.
Proof.
 intro L. rewrite bounded_equals_bulk by exact L.
 rewrite project_selected. unfold wholeRead. now rewrite project_content.
Qed.

Theorem replacement_ranks p s at_ n v :
 body p (splice s at_ n v)=splice (body p s) at_ n (body p v).
Proof.
 unfold body,splice. now rewrite !mapped_join,mapped_take,mapped_drop.
Qed.
Lemma reports_project p old fresh at_ n k :
 reports old fresh at_ n k -> reports (body p old) (body p fresh) at_ n k.
Proof.
 intros H removed added E. rewrite !positions in E.
 destruct (H removed added E) as [F R]. unfold outside,body.
 rewrite <- !mapped_take,<- !mapped_drop. now rewrite F,R.
Qed.
Theorem native_to_visible p old bs pos n k a b :
 let visible:=body p (firstn (length (wire bs)-1) (wire bs)) in
 reports old (wholeRead p bs) pos n k ->
 nativeExtent (Some (length old)) (Some (length (wholeRead p bs)))
           (Some pos) (Some n) (Some k)=Some (a,b) ->
 splice (body p old) pos a (body p (boundedRead p bs pos b))=visible.
Proof.
 intros visible H E. rewrite <-replacement_ranks.
 destruct (actual_bounds old (wholeRead p bs) pos n k E) as [_ B].
 unfold wholeRead in B. assert (K:forall s,length (map (unitAt p) s)=length s)
   by (induction s;cbn;congruence).
 rewrite K,Reload.keep_length in B by (apply le_bool,InputMethod.decrease).
 rewrite bounded_equals_bulk by exact B. rewrite (@exact_write old _ _ _ _ (H a b E)).
 unfold wholeRead. exact (project_content _ _).
Qed.

(* No inverse on all inputs. Consequently the original frame observation
   must remain available when one of these equal-looking units is used as
   evidence of identity. *)
Theorem no_inverse p a b : a<>b -> bodyUnit p a=bodyUnit p b ->
 forall decode:Text->Text,~(forall s,decode (body p s)=s).
Proof.
 intros N E decode Round.
 assert (K:body p [a]=body p [b]) by (unfold body;cbn [map];now rewrite E).
 apply (f_equal decode) in K. rewrite !Round in K. congruence.
Qed.
Print Assumptions same_slice.
Print Assumptions native_to_visible.
Print Assumptions no_inverse.

Require Import SignalRecovery.
(* Use the same normalized ends for both the physical receipt and the
   visible index. No caller-provided old state is accepted at a suffix. *)
Theorem index_at_every_callback paragraph limit before events :
 truthful paragraph before events ->
 forall prefix e rest, events=prefix++e::rest ->
 let previous:=observedEnd paragraph before prefix in
 let fresh:=wholeRead paragraph (blocks e) in
 (forall current,run paragraph limit before prefix=Some current ->
   current=previous /\
   (forall result,ordinary limit current fresh (extent e) (start e) (removed e) (added e)=Some result ->
     result=fresh /\ run paragraph limit before events=run paragraph limit result rest)) /\
 (forall take put,
  nativeExtent (Some (length previous)) (Some (length fresh)) (Some (start e))
    (Some (removed e)) (Some (added e))=Some (take,put) ->
  nativeExtent (Some (length (body paragraph previous))) (Some (length (body paragraph fresh)))
    (Some (start e)) (Some (removed e)) (Some (added e))=Some (take,put) /\
  splice (body paragraph previous) (start e) take
    (body paragraph (boundedRead paragraph (blocks e) (start e) put))=
    body paragraph fresh) /\
 (forall old refs prose observed root dest epoch editing offer isolated live groups ws base runs reader encode,
   classified paragraph (blocks e) previous old refs prose observed limit
      (lower (extent e)) (upper (extent e)) (start e) (removed e) (added e)
      root dest epoch editing offer isolated live groups ws base runs reader encode).
Proof.
 intros H prefix e rest E previous fresh.
 destruct (@at_every_callback paragraph limit before events H) as [_ Trace].
 destruct (Trace prefix e rest E) as [Step Route].
 split;[exact Step|]. split;[|exact Route].
 intros take put Ext. split;[now rewrite !positions|].
 subst events. destruct (@truthful_at paragraph prefix e rest before H) as [_ [R _]].
 pose proof (@native_to_visible paragraph previous (blocks e) (start e) (removed e) (added e)
                take put R Ext) as P.
 unfold fresh,wholeRead. now rewrite project_content.
Qed.
Print Assumptions index_at_every_callback.
