(* A document has two observations. Only the unit tape participates in
   Qt damage arithmetic. Eligibility for retaining a spelling must also
   account for every block header and every covered inline attribute,
   including sites whose unit slice is empty. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering StringEditor Native NativeEdit Rank Balance
 Selection Restriction Damage Bridge Reload IndexedRows ScopeBoundaries OwnerKernel
 OwnerPath OwnerReplay SemanticProgram SemanticChange StructuralIntent AuthoredFormat.
Require FragmentCoverage SourceSurvival PageUpdate PageSplice QtSliceProgram QtCalls SignalHistory SignalRecovery BodyProjection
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

Definition completeRow r:=covers (length (data r)) 0 (runs r).
Fixpoint completeRows xs :=
 match xs with []=>True | h::t=>completeRow h /\ completeRows t end.
Lemma same_range n : forall p l r,
 lookupRange p n l=lookupRange p n r ->
 forall i,i<n ->styleAt (p+i) l=styleAt (p+i) r.
Proof.
 induction n as [|n IH];intros p l r H [|i] L;try inversion L.
 all:cbn [lookupRange] in H;injection H as A B.
 all:try (rewrite <-plus_n_O;exact A).
 all:rewrite <-plus_n_Sm;exact (IH (S p) l r B i (le_S_n _ _ L)).
Qed.
Theorem one_row a b :
 nativeMatch a b=true <->signature a=signature b /\ completeRow a /\ completeRow b.
Proof.
 split.
 - intro N. split;[apply pack_equal,complete_comparison,N|].
   apply FragmentCoverage.native_iff in N. unfold completeRow. tauto.
 - intros [K [A B]]. apply FragmentCoverage.native_iff.
   unfold signature,inline in K. injection K as D S T.
   rewrite <-D in T. split;[exact D|]. split;[exact S|]. split;[exact A|]. split;[exact B|].
   exact (same_range _ _ _ _ T).
Qed.
Theorem all_rows xs : forall ys,
 matchesRows xs ys=true <->
 map signature xs=map signature ys /\ xs<>[] /\ completeRows xs /\ completeRows ys.
Proof.
 induction xs as [|x t IH];intros [|y u];try solve [cbn [map matchesRows];intuition discriminate].
 cbn [matchesRows map completeRows]. rewrite parts.
 destruct (nativeMatch x y) eqn:E.
 - apply one_row in E. specialize (IH u).
   destruct t,u;cbn [map completeRows] in *;intuition discriminate.
 - split;[discriminate|]. intro H. assert (M:nativeMatch x y=true) by (apply one_row;tauto).
   congruence.
Qed.
Lemma native_sound xs:forall ys,matchesRows xs ys=true ->
 sameOwner (map pack xs) (map pack ys)=true.
Proof. intros ys H. apply reuse_iff. apply all_rows in H. tauto. Qed.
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
(* Whole-document verification compares Qt raw text before any paragraph
   or table-edge normalization. It uses the very same fragment walk as
   owner replay. Equal normalized text is insufficient for this gate. *)
Definition nativeText d :=
 let tape:=QtSliceProgram.wire (unitsOf d) in firstn (length tape-1) tape.
Definition nativeGate pure d seen :=
 StructuralProgram.renderGate pure (nativeText d) (nativeText seen)
    (length (contents d)) (length (contents seen)) (frames d) (frames seen)
    (matchesRows (contents d) (contents seen)).
Theorem native_gate_iff pure a b :
 nativeGate pure a b=true <->
 nativeText a=nativeText b /\ contents a<>[] /\
 map signature (contents a)=map signature (contents b) /\
 completeRows (contents a) /\ completeRows (contents b) /\
 map (StructuralRoute.visibleGrid pure) (frames a)=
 map (StructuralRoute.visibleGrid pure) (frames b).
Proof.
 unfold nativeGate,StructuralProgram.renderGate.
 rewrite !andb_iff,equal_iff,StructuralRoute.grid_keys,all_rows.
 split;[tauto|]. intros [R [N [K [A [B G]]]]]. split;[|tauto].
 apply (f_equal (@length _)) in K. rewrite !ScopeBoundaries.map_length in K.
 split;[exact R|now rewrite K,self_equal].
Qed.
Theorem incomplete_rejected pure a b :
 (~completeRows (contents a) \/ ~completeRows (contents b)) ->
 nativeGate pure a b=false.
Proof.
 intro H. destruct (nativeGate _ _ _) eqn:E;[|reflexivity].
 apply native_gate_iff in E. tauto.
Qed.
Print Assumptions native_gate_iff.
Print Assumptions incomplete_rejected.
Definition coveredRows d seen :=
 forall i a b, atRow i (contents d)=Some a ->atRow i (contents seen)=Some b ->
   covers (length (data a)) 0 (runs a) /\ covers (length (data a)) 0 (runs b) /\
   (forall j,j<length (data a) ->exists f,
      styleAt j (runs a)=Some f /\ styleAt j (runs b)=Some f).
Definition observedAs p pure d seen :=
 appearance p pure d=appearance p pure seen /\ contents d<>[] /\
 nativeText d=nativeText seen /\ coveredRows d seen /\
 forall mode,sameAttributes mode (contents d) (contents seen).

Theorem gate_evidence p pure d seen :
 nativeGate pure d seen=true ->observedAs p pure d seen.
Proof.
 unfold nativeGate,StructuralProgram.renderGate.
 intro E. apply andb_iff in E as [[R _]%andb_iff [G U]%andb_iff].
 apply equal_iff in R. apply StructuralRoute.grid_keys in G.
 destruct (proj1 (reuse_iff _ _) (native_sound _ _ U)) as [K N].
 split.
 - assert (T:read p d=read p seen).
   { change (map (QtSliceProgram.unitAt p) (nativeText d)=
             map (QtSliceProgram.unitAt p) (nativeText seen)). now rewrite R. }
   unfold appearance. now rewrite T,K,G.
 - split;[exact N|]. split;[exact R|]. split;[|exact (all_attributes _ _ U)].
   intros i a b A B. pose proof (matching_row _ _ U i) as M. rewrite A,B in M.
   exact (complete_evidence _ _ _ _ _ _ M).
Qed.
Definition resolve pure d (decode:Text->Surface) b :=
 StructuralProgram.projectBody (fun t=>nativeGate pure d (decode t)) b.
Definition eligible b noTables r :=
 StructuralProgram.stageable r noTables (StructuralProgram.editText b)
   (StructuralProgram.beforeText b) (StructuralProgram.sourceWire b).

(* No free "general" wire. This includes literal cell cuts and every
   projection that bypasses the structural draft. Inexact outputs carry
   the export to recovery but cannot be staged through the exact path. *)
Theorem checked_offer p pure d decode b :
 let r:=resolve pure d decode b in
 (snd r=true -> observedAs p pure d (decode (fst r))) /\
 (snd r=false -> fst r=StructuralProgram.liveExport b /\ forall tables,eligible b tables r=false) /\
 (forall noTables,eligible b noTables r=true ->
    observedAs p pure d (decode (fst r)) /\
    (noTables=false -> StructuralProgram.editText b<>StructuralProgram.beforeText b ->
      fst r<>StructuralProgram.sourceWire b)).
Proof.
 intro r. pose proof (StructuralRoute.body_replay (fun t=>nativeGate pure d (decode t)) b) as H. unfold StructuralRoute.replayed in H. fold (resolve pure d decode b) in H. fold r in H.
 split.
 - intro E. rewrite E in H. now apply gate_evidence.
 - split.
   + intro E. rewrite E in H. split;[exact H|]. intro tables.
     unfold eligible,StructuralProgram.stageable. now rewrite E.
   + intros noTables E.
     destruct (StructuralRoute.stage_replay (fun t=>nativeGate pure d (decode t)) b noTables E) as [G D].
     split;[now apply gate_evidence|exact D].
Qed.

Theorem stale_result p pure d previous decode b :
 appearance p pure d<>appearance p pure previous ->
 let result:=resolve pure d decode b in
 appearance p pure (decode (fst result))=appearance p pure previous ->
 snd result=false /\ fst result=StructuralProgram.liveExport b /\
 forall tables,eligible b tables result=false.
Proof.
 intros D result E. destruct (checked_offer p pure d decode b) as [A [B _]].
 fold result in A,B. destruct (snd result) eqn:F.
 - exfalso. apply D. exact (eq_trans (proj1 (A eq_refl)) E).
 - split;[reflexivity|apply B;reflexivity].
Qed.
Print Assumptions checked_offer.
Print Assumptions stale_result.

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
 (forall decode b,
   let r:=resolve pure live decode b in
   (snd r=true -> observedAs p pure live (decode (fst r))) /\
   (appearance p pure live<>appearance p pure previous ->
    StructuralProgram.equivalent pure (project p live) (project p previous)=false /\
    (appearance p pure (decode (fst r))=appearance p pure previous ->
     snd r=false /\ fst r=StructuralProgram.liveExport b /\
     forall tables,eligible b tables r=false))) /\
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
   + intros decode b r. split;[exact (proj1 (checked_offer p pure live decode b))|].
     intro D. split;[now apply change_rejects|].
     exact (stale_result p pure live previous decode b D).
   + intros j m pre old post wire parse liveRows source. split;[apply replay_sound|].
     split;[|apply local_write]. intros base pages out.
     exact (retained_publication cap base pre old post wire liveRows parse pages out).
Qed.
Print Assumptions at_every_action.
