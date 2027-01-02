(* Compose a rank observed on the actual Qt document with the native
   storage action, including any prefix of earlier edits and later
   restores. No equality between imported and advertised code is assumed. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Native NativeEdit Rendering StringEditor
 Rank Balance Selection Restriction Damage ScopeBoundaries OwnerVersions
 HistoryPublication SessionHistory ObservedSession ClipboardTransferProgram
 ClipboardIngress ClipboardReceipt ClipboardRoundTrip.
Require ClipboardDelivery ClipboardOrigin FencedCommand DirectPaste AuthorityTrace
 SourceSurvival SourceCall PageSplice InlineScope Lifetime WriteState.

Fixpoint atCode n (cs:list Claim) :=
 match n,cs with _,[]=>None|0,c::_=>Some c|S k,_::t=>atCode k t end.
Lemma read_index pre c post:atCode (length pre) (pre++c::post)=Some c.
Proof. induction pre;[reflexivity|exact IHpre]. Qed.
Definition observedCode token cs ss bs rank:=
 match accepted token cs ss bs with Some actual=>atCode rank actual|None=>None end.
Theorem from_initial token above c below ss bs observed :
 observedCode token (above++c::below) ss bs (length above)=Some observed ->
 observed=expected c /\
 exists l s r before b after,ss=l++s::r /\ bs=before++b::after /\
 length l=length above /\ length before=length above /\
 confirmed (relocated (consumed l) (inserted above) s) c b.
Proof.
 unfold observedCode. destruct (accepted _ _ _ _) as [xs|] eqn:E;[|discriminate].
 destruct (delivered_values _ _ _ _ _ E) as [_ [P Q]].
 rewrite Q. unfold origins. rewrite InlineScope.map_concat,<-(@map_length _ _ expected above).
 cbn [map]. rewrite read_index. injection 1 as <-. split;[reflexivity|].
 rewrite map_length. exact (ClipboardReceipt.at_rank _ above c below _ _ _ _ P eq_refl).
Qed.
Definition envelope self lo hi maximum first last pre post protect wave observed:=
 DirectPaste.input self lo hi
   (ClipboardDelivery.surround pre post (storage protect wave observed)) maximum first last.

Theorem inserted_occurrence p limit cap ceiling read survey base start final history rest req m point
 token above below ss bs f block text lang actual self lo hi maximum first last pre post protect wave :
 let c:=ClipboardDelivery.authored f block text lang in
 observedCode token (above++c::below) ss bs (length above)=Some actual ->
 let input:=envelope self lo hi maximum first last pre post protect wave actual in
 let action:=Insert req m point input in
 let trace:=history++action::rest in
 AuthorityTrace.boundVersions p limit cap ceiling read survey base start trace final ->
 exists s u,let k:=length history in
   Steps p limit cap ceiling start history s /\
   project p ceiling s action=Some u /\ Steps p limit cap ceiling u rest final /\
   AuthorityTrace.consistent p read survey k s /\
   AuthorityTrace.consistent p read survey (S k) u /\
   AuthorityTrace.consistent p read survey (length trace) final /\
   notice p cap survey k s u /\
   first=DirectPaste.clock (doc s) /\ last=DirectPaste.clock (doc s) /\
   DirectPaste.clock (doc u)=Lifetime.bump ceiling (DirectPaste.clock (doc s)) /\
   owner actual=f /\ data actual=units text /\ fenced actual=block /\
   (exists l removed r,raw (doc s)=l++removed++r /\ length l=lo /\ length removed=hi-lo /\
     raw (doc u)=l++units pre++storage protect wave actual++units post++r) /\
   retrieved wave c (selected (raw (doc u)) (lo+length (units pre))
                              (length (storage protect wave actual))) /\
   SourceSurvival.RetainedAfter base (raw (doc u)) (pages (doc u)) /\
   (forall j x,lo<=j ->j<lo+length (units (DirectPaste.inserted input)) ->
     ~PageSplice.owns (pages (doc u)) j x).
Proof.
 intros c O input action trace [_ [Last Each]].
 destruct (Each history action rest eq_refl)
   as [s [u [S [J [T [L [R [_ [_ [D [N _]]]]]]]]]]].
 exists s,u. cbn zeta.
 split;[exact S|]. split;[exact J|]. split;[exact T|].
 split;[exact L|]. split;[exact R|]. split;[exact Last|]. split;[exact N|].
 change (Evidence p limit cap ceiling base s (Insert req m point input) u) in D.
 destruct D as [_ [_ [_ [X [Y [Z [F [K [G _]]]]]]]]].
 split;[exact X|]. split;[exact Y|]. split;[exact Z|].
 pose proof (proj1 (from_initial _ _ _ _ _ _ _ O)) as A. subst actual.
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 destruct (SourceSurvival.published _ _ _ _ _ _ F)
    as [l [x [r [B [W [P [Q _]]]]]]].
 change (length l=lo) in P. change (length x=hi-lo) in Q.
 change (raw (doc u)=l++units (ClipboardDelivery.surround pre post (storage protect wave (expected c)))++r) in W.
 rewrite ClipboardDelivery.interior_wire in W by apply ClipboardDelivery.storage_bytes.
 rewrite <-!app_assoc in W.
 split.
 - exists l,x,r. auto.
 - split;[|exact (conj K G)].
   rewrite W,<-P,<-length_app,(app_assoc l (units pre)),copy_exact. apply retrieves.
Qed.
Print Assumptions from_initial.
Print Assumptions inserted_occurrence.
