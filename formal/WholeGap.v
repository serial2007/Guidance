(* The candidate returned to GapWriter covers the entire grant, even
   when the receipt changes only its interior. Derive the old and new
   pieces without accepting an allegedly correct pre-split fragment. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender NativeEdit Native Operations Rank Balance StringEditor
 Selection Restriction Damage QtNotification SparseReplay Gap CellSpellingProgram
 CellSpelling OwnerPath OwnerReplay RecoveryPath RecoveryTotal StructuralProgram StructuralRoute.
Set Implicit Arguments.

Lemma factor_grant (source:Text) start stop l h :
 start<=l -> l<=h -> h<=stop -> stop<=length source ->
 exists before pre body post tail,
 source=before++pre++body++post++tail /\ length before=start /\
 length pre=l-start /\ length body=h-l /\ length post=stop-h.
Proof.
 intros L M R S. apply factor.
 rewrite !assoc,(count_gap L),(count_gap M),(count_gap R). exact S.
Qed.

Theorem inner_is_global source start stop l h value :
 start<=l -> l<=h -> h<=stop -> stop<=length source ->
 splice source start (stop-start) (replaceInside source start stop l h value)=
 splice source l (h-l) value.
Proof.
 intros L M R S.
 destruct (@factor_grant source start stop l h L M R S)
   as [before [pre [body [post [tail [D [A [B [C E]]]]]]]]].
 assert (W:length (pre++body++post)=stop-start).
 { rewrite !length_app,B,C,E.
   rewrite <- (sub_plus start (l-start+(h-l+(stop-h)))).
   rewrite !assoc,(count_gap L),(count_gap M),(count_gap R). reflexivity. }
 assert (P:length before+length pre=l) by now rewrite A,B,(count_gap L).
 unfold replaceInside.
 assert (U:selected source start (stop-start)=pre++body++post).
 { rewrite D,<-W,<-A,(app_assoc body post tail),(app_assoc pre (body++post) tail). apply copy_exact. }
 rewrite U,<-B,<-C,write_exact.
 assert (G:splice source start (stop-start) (pre++value++post)=
           before++(pre++value++post)++tail).
 { rewrite D,<-W,<-A,(app_assoc body post tail),(app_assoc pre (body++post) tail). apply write_exact. }
 rewrite G,D,<-P. symmetry. apply trimmed_write.
Qed.

Definition deliver source start stop l h isolated live blocks candidates
   (write:list Atom->Text) first past base runs :=
 splice source start (stop-start)
   (chooseGap isolated live blocks candidates
     (replaceInside source start stop l h (write (liveUnits first past base runs)))).

(* The accepted branch is bound to the actual observed metadata.
   Otherwise compute the exact fallback slice including empty deletions,
   independent of the number or values of rejected alternatives. *)
Theorem total_delivery source start stop innerLo innerHi x y removed
    isolated live blocks candidates write first past base runs :
 start<=innerLo -> innerLo<=innerHi -> innerHi<=stop -> stop<=length source ->
 let '(l,h):=inner innerLo innerHi x y removed in
 let result:=deliver source start stop l h isolated live blocks candidates write first past base runs in
 let clipped:=interval (first-base) (past-base) (all runs) in
 start<=l /\ l<=h /\ h<=stop /\
 ((exists earlier t later, candidates=earlier++t::later /\ Failed isolated live blocks earlier /\
    accepted isolated live blocks t /\ result=splice source start (stop-start) (wire t)) \/
   (Failed isolated live blocks candidates /\ result=splice source l (h-l) (write clipped))).
Proof.
 intros A B C D.
 pose proof (@no_widen innerLo innerHi x y removed B) as K.
 destruct (inner _ _ _ _ _) as [l h]. destruct K as [L [M [R _]]].
 pose proof (trans A L) as P. pose proof (trans R C) as U.
 split;[exact P|]. split;[exact M|]. split;[exact U|].
 unfold deliver.
 destruct (choose_exact isolated live blocks candidates
     (replaceInside source start stop l h (write (liveUnits first past base runs))))
   as [[a [t [z [E [F [G W]]]]]]|[F W]].
 - left. exists a,t,z. rewrite W. auto.
 - right. split;[exact F|]. rewrite W,clip_exact.
   now apply inner_is_global.
Qed.

Lemma outside_choice source start stop value :
 start<=stop -> stop<=length source ->
 let result:=splice source start (stop-start) value in
 firstn start result=firstn start source /\
 skipn (start+length value) result=skipn stop source.
Proof.
 intros A Z. unfold splice. rewrite (count_gap A).
 pose proof (Reload.keep_length source start (proj1 (le_bool _ _) (trans A Z))) as E.
 pose proof (keep_prefix (firstn start source) (value++skipn stop source)) as F.
 pose proof (drop_prefix (firstn start source++value) (skipn stop source)) as U.
 rewrite length_app,E,<-app_assoc in U. rewrite E in F. auto.
Qed.
Theorem protected_wings source start stop l h isolated live blocks candidates write first past base runs :
 start<=stop -> stop<=length source ->
 let result:=deliver source start stop l h isolated live blocks candidates write first past base runs in
 exists width, firstn start result=firstn start source /\ skipn (start+width) result=skipn stop source.
Proof.
 intros A B. unfold deliver. generalize (chooseGap isolated live blocks candidates (replaceInside source start stop l h (write (liveUnits first past base runs)))).
 intro v. exists (length v). now apply outside_choice.
Qed.
Print Assumptions inner_is_global.
Print Assumptions total_delivery.
Print Assumptions protected_wings.
