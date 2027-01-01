(* A document has two observations. Only the unit tape participates in
   Qt damage arithmetic. Eligibility for retaining a spelling must also
   account for every block header and every covered inline attribute,
   including sites whose unit slice is empty. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering StringEditor Native NativeEdit Rank Balance
 Selection Restriction Damage Bridge Reload IndexedRows ScopeBoundaries OwnerKernel
 OwnerPath OwnerReplay SemanticProgram SemanticChange StructuralIntent AuthoredFormat.
Require SourceSurvival PageUpdate PageSplice QtSliceProgram QtCalls SignalHistory SignalRecovery BodyProjection
 StructuralProgram StructuralRoute RecoveryTotal FrozenPairing Commands.

(* Each face is the exact tuple of authored properties for the fragment
   kind. Offsets and fragment boundaries are not part of an attribute. *)
Fixpoint lookupRange start n rs:list (option Text) :=
 match n with 0=>[]|S k=>styleAt start rs::lookupRange (S start) k rs end.
Definition inline r:=lookupRange 0 (length (data r)) (runs r).
Lemma exact_range rs ts : (forall p,styleAt p rs=styleAt p ts) ->
 forall n a,lookupRange a n rs=lookupRange a n ts.
Proof. intro E. induction n;intro a;[reflexivity|]. cbn [lookupRange]. now rewrite E,IHn. Qed.
Definition signature r:=(data r,shape r,inline r).
Definition pack r:=observation (shape r) (data r) (encode (inline r)).
Lemma pack_equal a b:pack a=pack b <->signature a=signature b.
Proof.
 split;intro E.
 - pose proof (f_equal OwnerPath.role E) as K. pose proof (f_equal OwnerPath.glyphs E) as X.
   pose proof (f_equal OwnerPath.inlineKey E) as Y. cbn [pack observation role glyphs inlineKey] in K,X,Y.
   assert (A:shape a=shape b) by (apply all_properties,equal_iff;exact K).
   apply injective in Y. unfold signature. now rewrite A,X,Y.
 - unfold signature in E. injection E as X K Y. unfold pack. now rewrite X,K,Y.
Qed.
Theorem complete_comparison a b :
 nativeMatch a b=true -> pack a=pack b.
Proof.
 intro N. destruct (no_text_shortcut _ _ _ _ _ _ N) as [X [S [_ F]]].
 apply pack_equal. unfold signature,inline. now rewrite X,S,(exact_range _ _ F).
Qed.
Lemma parts {A:Type} (x y:A) xs ys:x::xs=y::ys <-> x=y /\ xs=ys.
Proof. split;[intro E;now injection E|intros [-> ->];reflexivity]. Qed.
Lemma all_equal xs:forall ys,map pack xs=map pack ys <->map signature xs=map signature ys.
Proof.
 induction xs;intros [|b ys];try (split;discriminate);try (split;reflexivity).
 cbn [map]. rewrite !parts,pack_equal,IHxs. reflexivity.
Qed.
Theorem reuse_iff xs ys:
 sameOwner (map pack xs) (map pack ys)=true <->
 map signature xs=map signature ys /\ xs<>[].
Proof.
 rewrite same_owner_iff,all_equal. destruct xs;cbn [map];intuition discriminate.
Qed.

(* Soundness is one-way. A fragmented observation may be conservatively
   regenerated. Only a successful traversal can authorize old spelling. *)
Lemma native_sound xs:forall ys,matchesRows xs ys=true ->
 sameOwner (map pack xs) (map pack ys)=true.
Proof.
 induction xs as [|x xs IH];intros [|y ys] H;try discriminate.
 cbn [matchesRows] in H. destruct (nativeMatch x y) eqn:C;[|discriminate].
 apply complete_comparison in C. apply same_owner_iff. split;[|discriminate].
 cbn [map]. rewrite C. f_equal.
 destruct xs,ys;try discriminate;try reflexivity.
 exact (proj1 (proj1 (same_owner_iff _ _) (IH _ H))).
Qed.
Theorem replay_sound old generated live parse :
 finishWire old generated live parse<>generated ->
 old<>[] /\ finishWire old generated live parse=old /\
 map signature live=map signature (parse old) /\ live<>[] /\
 (forall pure,sameAttributes pure live (parse old)).
Proof.
 unfold finishWire. destruct (andb _ _) eqn:H;[|tauto].
 intro D. apply andb_iff in H as [G M].
 pose proof (all_attributes _ _ M) as A.
 apply native_sound,reuse_iff in M. split;[intro E;rewrite E in G;discriminate|tauto].
Qed.
Theorem local_write cap pre old post wire live parse :
 let source:=pre++old++post in
 (old=[] \/ map signature live<>map signature (parse old)) ->
 length source<=cap -> length (pre++wire++post)<=cap ->
 seam source (length pre)=true -> seam source (length pre+length old)=true ->
 finish cap pre old post wire live parse=Some (pre++wire++post) /\
 selected (pre++wire++post) (length pre) (length wire)=wire /\
 splice (pre++wire++post) (length pre) (length wire) old=source.
Proof.
 intros source D A B L R.
 assert (F:finishWire old wire live parse=wire).
 { unfold finishWire. destruct (andb _ _) eqn:H;[|reflexivity].
   apply andb_iff in H as [G M]. apply native_sound,reuse_iff in M.
   destruct D as [E|E];[rewrite E in G;discriminate|tauto]. }
 unfold finish. rewrite F.
 split;[exact (@Commands.full_intent cap pre old post wire A B L R)|].
 split;[apply copy_exact|apply write_exact].
Qed.
Print Assumptions replay_sound.

Record Surface:=surface { contents:list ObservedRow; frames:list StructuralProgram.Grid }.
Definition unitsOf d:=map (fun r=>(data r,edge r)) (contents d).
Definition read p d:=QtSliceProgram.wholeRead p (unitsOf d).
Definition project p d:=StructuralProgram.projection (read p d) (map pack (contents d)) (frames d).
Definition appearance p pure d:=
 (read p d,map signature (contents d),map (StructuralRoute.visibleGrid pure) (frames d)).
Theorem full_observation p pure a b :
 StructuralProgram.equivalent pure (project p a) (project p b)=true <->
 appearance p pure a=appearance p pure b /\ contents a<>[].
Proof.
 rewrite StructuralRoute.equivalent_iff. unfold StructuralRoute.agreesWith,appearance.
 cbn [project StructuralProgram.rawText StructuralProgram.rows StructuralProgram.tables].
 rewrite all_equal. split.
 - intros [R [F [N G]]]. rewrite R,F,G. split;[reflexivity|intros Z;rewrite Z in N;contradiction].
 - intros [H N]. injection H as A B C. repeat split;try assumption.
   destruct (contents a);[contradiction|discriminate].
Qed.
Theorem change_rejects p pure a b :
 appearance p pure a<>appearance p pure b ->
 StructuralProgram.equivalent pure (project p a) (project p b)=false.
Proof.
 intro D. destruct (StructuralProgram.equivalent _ _ _) eqn:E;[|reflexivity].
 apply full_observation in E. tauto.
Qed.
Theorem any_owner limit pre old post generated prior now :
 let source:=pre++old++post in let slot:=bound (length pre) (length pre+length old) in
 map signature prior<>map signature now ->
 length source<=limit ->length (pre++generated++post)<=limit ->
 seam source (length pre)=true ->seam source (length pre+length old)=true ->
 publish limit source slot generated (map pack prior) (map pack now)=Some (pre++generated++post) /\
 selected (pre++generated++post) (length pre) (length generated)=generated /\
 splice (pre++generated++post) (length pre) (length generated) old=source.
Proof.
 intros src slot D A B L R. apply command_write;try assumption.
 right. intro E. apply D,all_equal. now symmetry.
Qed.
Print Assumptions complete_comparison.
Print Assumptions full_observation.
Print Assumptions any_owner.

(* A complete observation is sampled at the command boundary. No callback
   is postulated here, including for a command editing an empty block. *)
Record Action:=act { notices:list QtCalls.Event; sampled:Surface }.
Fixpoint latest (before:Surface) (xs:list Action):Surface:=
 match xs with []=>before|a::rest=>latest (sampled a) rest end.
Lemma latest_cut prefix a rest:forall before,
 latest before (prefix++a::rest)=latest (sampled a) rest.
Proof. induction prefix;intros before;[reflexivity|apply IHprefix]. Qed.
Definition window (d:Surface) i k:=firstn k (skipn i (contents d)).
Definition resolve p pure d (decode:Text->Surface) current sized draft sibling old general same :=
 let parse:=fun t=>project p (decode t) in
 let view:=project p d in
 StructuralProgram.projectBody None
  (StructuralProgram.structuralSpelling current sized pure view parse draft)
  sibling old general same (fun wire=>StructuralProgram.equivalent pure view (parse wire)).
Theorem decoded_or_encoded p pure d decode current sized draft sibling old general same :
 let result:=resolve p pure d decode current sized draft sibling old general same in
 (appearance p pure d=appearance p pure (decode result) /\ contents d<>[]) \/ result=general.
Proof.
 intro result. destruct (@StructuralRoute.structural_or_general current sized pure (project p d)
   (fun t=>project p (decode t)) draft sibling old general same) as [A|B].
 - left. apply full_observation,StructuralRoute.equivalent_iff. exact A.
 - right. exact B.
Qed.
Lemma stale_result p pure d previous decode current sized draft sibling old general same :
 appearance p pure d<>appearance p pure previous ->
 let result:=resolve p pure d decode current sized draft sibling old general same in
 appearance p pure (decode result)=appearance p pure previous -> result=general.
Proof.
 intros D result E.
 destruct (decoded_or_encoded p pure d decode current sized draft sibling old general same) as [[H _]|F].
 - exfalso. apply D. exact (eq_trans H E).
 - exact F.
Qed.

Module Physical.
Import QtSliceProgram QtCalls SignalHistory SignalRecovery BodyProjection.
Definition receipt paragraph limit before events : Prop :=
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
End Physical.

(* Keep the actual chosen payload, including successful retention. This
   is the slice before optional historical footer reconciliation. *)
Theorem retained_publication cap base pre old post wire live parse pages out :
 let source:=pre++old++post in
 let emitted:=finishWire old wire live parse in
 let next:=PageUpdate.project (length pre) (length old) (length emitted) pages in
 SourceSurvival.Written base source pages ->
 finish cap pre old post wire live parse=Some out ->
 SourceSurvival.RetainedAfter base out next /\
 (forall i x,length pre<=i ->i<length pre+length emitted -> ~PageSplice.owns next i x) /\
 (forall i x,PageSplice.owns next i x <->
   (PageSplice.owns pages i x /\ i<length pre) \/
   (exists d,i=length pre+length emitted+d /\ PageSplice.owns pages (length pre+length old+d) x)).
Proof.
 intros source emitted next W H.
 pose proof (SourceSurvival.next_version base source pages (length pre) (length pre+length old)
                cap emitted out W H) as K.
 now rewrite sub_plus in K.
Qed.

(* Command order fixes the previous observation for the ordinary receipt,
   the stale-draft check and the local owner. None of the latter two
   conclusions relies on truthful, non-empty or successful notifications. *)
Theorem at_every_action p pure cap initial actions :
 forall prefix a rest,actions=prefix++a::rest ->
 let previous:=latest initial prefix in let live:=sampled a in
 let prior:=read p previous in
 latest initial actions=latest live rest /\
 Physical.receipt p cap prior (notices a) /\
 (QtCalls.truthful p prior (notices a) ->
  forall result,QtCalls.run p cap prior (notices a)=Some result ->
  result=QtCalls.observedEnd p prior (notices a) /\
  (result=read p live ->
    (StructuralProgram.equivalent pure (project p live) (project p previous)=true <->
      result=prior /\ map signature (contents live)=map signature (contents previous) /\
      map (StructuralRoute.visibleGrid pure) (frames live)=
      map (StructuralRoute.visibleGrid pure) (frames previous) /\ contents live<>[]))) /\
 (appearance p pure live<>appearance p pure previous ->
    StructuralProgram.equivalent pure (project p live) (project p previous)=false /\
    forall decode current sized draft sibling old general same,
     let result:=resolve p pure live decode current sized draft sibling old general same in
     appearance p pure (decode result)=appearance p pure previous -> result=general) /\
 (forall j m pre old post wire parse,
    let liveRows:=window live j m in let source:=pre++old++post in
    (finishWire old wire liveRows parse<>wire ->
      old<>[] /\ finishWire old wire liveRows parse=old /\
      map signature liveRows=map signature (parse old) /\ liveRows<>[] /\
      (forall mode,sameAttributes mode liveRows (parse old))) /\
    (forall base pages out,
      SourceSurvival.Written base source pages ->
      finish cap pre old post wire liveRows parse=Some out ->
      let emitted:=finishWire old wire liveRows parse in
      let next:=PageUpdate.project (length pre) (length old) (length emitted) pages in
      SourceSurvival.RetainedAfter base out next /\
      (forall i x,length pre<=i ->i<length pre+length emitted -> ~PageSplice.owns next i x) /\
      (forall i x,PageSplice.owns next i x <->
       (PageSplice.owns pages i x /\ i<length pre) \/
       (exists d,i=length pre+length emitted+d /\ PageSplice.owns pages (length pre+length old+d) x))) /\
    ((old=[] \/ map signature liveRows<>map signature (parse old)) ->
    length source<=cap -> length (pre++wire++post)<=cap ->
    seam source (length pre)=true -> seam source (length pre+length old)=true ->
    finish cap pre old post wire liveRows parse=Some (pre++wire++post) /\
    selected (pre++wire++post) (length pre) (length wire)=wire /\
    splice (pre++wire++post) (length pre) (length wire) old=source)).
Proof.
 intros prefix a rest E previous live prior.
 split;[rewrite E;apply latest_cut|].
 split;[exact (@BodyProjection.index_at_every_callback p cap prior (notices a))|].
 split.
 - intros H result R. split;[exact (@QtCalls.every_prefix p cap (notices a) prior result H R)|].
   intro F. rewrite full_observation,F. unfold appearance,prior.
   split.
   + intros [A N]. injection A as X Y Z. auto.
   + intros [X [Y [Z N]]]. now rewrite X,Y,Z.
 - split.
   + intro D. split;[now apply change_rejects|].
     intros. eapply stale_result;[exact D|eassumption].
   + intros j m pre old post wire parse liveRows source. split;[apply replay_sound|].
     split;[|apply local_write]. intros base pages out.
     exact (retained_publication cap base pre old post wire liveRows parse pages out).
Qed.
Print Assumptions at_every_action.
