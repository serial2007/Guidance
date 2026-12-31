(* Carry both branches to the actual logical write. Proposals are
   strings. Each observation is made on precisely that proposal in its
   own read window. The observer and serializer remain explicit. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering NativeEdit StringEditor Rank
  SourceRows SourceMarkup SourceDisplay LiveEdit RenderModel
  QtSliceProgram QtSlices PlanProgram DeliveryProgram NotificationFrame
  OwnerPath OwnerReplay CellSpellingProgram CellSpelling RecoveryPath RecoveryTotal
  StructuralProgram StructuralRoute ObservedRecovery WholeGap TotalRecovery
  UnifiedPairing UnifiedClosure RecoveryPublication NotificationPairing
  ReceiptCut OccurrenceClosure FencedCommand.
Set Implicit Arguments.

Record Window := windowAt { prior:Text; fragment:string; following:Text }.
Definition observe (reader:Window->Projection) w :=
 let p:=reader w in candidate (units (fragment w)) (rawText p) (rows p).
Lemma actual_proposal reader ws pre t post :
 map (observe reader) ws=pre++t::post ->
 exists w,DelimiterCuts.In w ws /\ t=observe reader w.
Proof.
 revert ws. induction pre as [|x pre IH];intros [|w ws] D;try discriminate.
 - cbn in D. injection D as T _. exists w. split;[left;reflexivity|congruence].
 - cbn in D. injection D as _ F. destruct (IH ws F) as [y [Y P]].
   exists y. split;[now right|assumption].
Qed.

Definition replayResult old c isolated live blocks ws base start width runs reader
    (encode:list Atom->string) :=
 contiguous (units old) c isolated live blocks (map (observe reader) ws)
    (fun atoms=>units (encode atoms)) start (start+width) base runs.

(* Admissibility stays explicit. The theorem does not claim success
   on an invalid seam. The statement holds for either selection direction. *)
Definition committed old a z value result limit :=
 forall cfg nc reverse cuts,
 writable limit old a (z-a) value=true ->
 let m:=afterWrite old cfg nc limit reverse (cut a a z z) value in
 units (diskOf cuts m)=result /\
 StringEditor.source (store m)=diskOf cuts m /\ StringEditor.source (window m)=diskOf cuts m /\
 shown (pixelsIn m)=reopen nc (diskOf cuts m) /\ freshlyPaired cfg nc old (diskOf cuts m).
Lemma write_result old a z value limit :
 a<=z -> z<=StringEditor.size old ->
 committed old a z value (splice (units old) a (z-a) (units value)) limit.
Proof.
 intros A B cfg nc rev cuts W m.
 destruct (@write_bridge old cfg nc limit rev (cut a a z z) value cuts A B W)
   as [X [Y [D [_ [S R]]]]]. fold m in X,Y,D,S.
 rewrite D. split;[unfold rewritten;apply valid_splice|]. auto 8.
Qed.

Theorem notification_whole paragraph bs (before:Text) old refs prose observed ordinal id pos
  limit p l k r tail mo mn isolated live blocks ws base runs reader (encode:list Atom->string) :
 let ts:=tokens refs (units old) in
 let view:=wholeRead paragraph bs in
 let at_:=p+l in
 length before=columns (countOf prose) ts -> length before=p+l+1+r+tail ->
 length view=p+l+k+r+tail ->
 Nat.leb (length before) limit=true -> Nat.leb (length view) limit=true ->
 (mo=true -> tail=0) -> (mn=true -> tail=0) ->
 outside before view p (l+1+r) (l+k+r) ->
 retained (equalSlice (selected before) (selected view)) (receipt at_ 1 k)
           p (l+1+r) (l+k+r) None=true ->
 resolve prose ts observed at_=Some (ordinal,id,pos) ->
 exists c,
   let result:=replayResult old c isolated live blocks ws base at_ k runs reader encode in
   let clipped:=interval (at_-base) (at_+k-base) (all runs) in
   splice before at_ 1 (boundedRead paragraph bs at_ k)=view /\
   RecoveryTotal.nth observed ordinal=Some (Some id) /\ beginAt c=pos /\
   (exists width,firstn (low c) result=firstn (low c) (units old) /\
                 skipn (low c+width) result=skipn (high c) (units old)) /\
   ((exists w,DelimiterCuts.In w ws /\ rawText (reader w)=isolated /\
        rawText (reader w)=live /\ rows (reader w)=blocks /\ blocks<>[] /\
        committed old (low c) (high c) (fragment w) result limit) \/
    (Failed isolated live blocks (map (observe reader) ws) /\
       result=splice (units old) pos (past c-pos) (units (encode clipped)) /\
       committed old pos (past c) (encode clipped) result limit)).
Proof.
 intros ts view at_ D O N L M A B X G Res.
 destruct (@bound_delivery paragraph bs before old refs prose observed ordinal id pos
    limit p l k r tail mo mn isolated live blocks (map (observe reader) ws) base runs
    (fun atoms=>units (encode atoms)) D O N L M A B X G Res)
    as [c [pre [t [post [E [I [K [Q [C [Addr [P [Z [U Y]]]]]]]]]]]]].
 exists c. split;[exact Q|]. split;[exact K|]. split;[exact P|]. split;[exact U|].
 rewrite O in L. rewrite N in M. assert (One:1<>0) by discriminate.
 destruct (@qt_columns limit p l 1 k r tail mo mn _ _ c L M A B One C)
   as [x [y [_ [_ [_ [_ [Low [T [High Size]]]]]]]]].
 assert (LE:beginAt c<=past c) by (eapply trans;[apply le_S,le_n|exact T]).
 destruct Y as [[a [t' [b [Candidates [_ [ok W]]]]]]|[F W]].
 - left. destruct (@actual_proposal reader ws a t' b Candidates) as [w [Found ->]].
   destruct ok as [first [second [R H]]]. exists w.
   split;[exact Found|]. split;[exact first|]. split;[exact second|].
   split;[symmetry;exact R|]. split;[exact H|].
   unfold replayResult,at_. rewrite W. apply write_result;[|exact Size].
   exact (trans Low (trans LE High)).
 - right. split;[exact F|].
   assert (Exact:forall value, splice (units old) pos (past c-pos) value=
           flat_map slice pre++value++flat_map slice post).
   { intro value. rewrite Z,Addr,sub_plus.
     pose proof (lex_exact (length (units old)) refs None (units old)) as E0.
     change (flat_map slice (tokens refs (units old))=units old) in E0. rewrite E,DelimiterCuts.join_slices in E0.
     cbn [flat_map] in E0. rewrite <-E0. apply write_exact. }
   unfold replayResult,at_. split;[now rewrite Exact|].
   rewrite W,<-Exact. apply write_result;[now rewrite <-P|exact (trans High Size)].
Qed.
Print Assumptions notification_whole.
