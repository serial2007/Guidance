(* Positions are derived from the complete serialized row. The only
   interface to the editor cursor map is the list of raw code intervals.
   No list of proposed positions is used to decode the source. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rank StringEditor NativeEdit SourceLex
 SourceMarkup ObjectStream CodeSpanProgram CodePayload CodeSpan CodeStream
 CodeSeam RecoveryPath.
Set Implicit Arguments.

Definition typed p := tokenAt (encode p) (op (nextToken [] None (encode p))).
Definition bridge a b :=
 if joins a b then [tokenAt separator comment] else [].
Fixpoint events parts :=
 match parts with
 | []=>[]
 | x::xs=>typed x::bridge (encode x) (rightWire xs)++events xs end.
Lemma typed_in_context refs prior x rest :
 let suffix:=if joins (encode x) rest then separator++rest else rest in
 nextToken refs prior (encode x++suffix)=take (length (encode x)) (instruction (typed x)).
Proof.
 intro suffix. unfold typed. cbn [instruction]. destruct x as [i|more data].
 - destruct (exact_item i) as [_ [k [_ E]]]. cbn [encode].
   pose proof (E [] None []) as H. rewrite ScopeBoundaries.append_nil in H.
   now rewrite H,E.
 - cbn [encode]. pose proof (@code_round_trip [] None more data [] eq_refl) as H.
   cbn zeta in H. rewrite ScopeBoundaries.append_nil in H. rewrite H. apply code_round_trip.
   unfold suffix. rewrite join_edges. cbn [encode]. rewrite code_end.
   destruct (begins rest) eqn:B;[reflexivity|exact B].
Qed.
Lemma typed_code more s :
 typed (Snippet more s)=tokenAt (writeCode more s) (CodeRun s).
Proof.
 unfold typed. cbn [encode]. pose proof (@code_round_trip [] None more s [] eq_refl) as H.
 cbn zeta in H. rewrite ScopeBoundaries.append_nil in H. now rewrite H.
Qed.
Lemma lex_events refs parts : forall n prior, length (rightWire parts)<=n ->
 lex n refs prior (rightWire parts)=events parts.
Proof.
 induction parts as [|p ps IH];intros n prior H;[now destruct n|].
 pose proof (proj1 (read_one refs prior p (rightWire ps))) as N.
 pose proof (typed_in_context refs prior p (rightWire ps)) as E.
 cbn [rightWire events] in H |- *. unfold stitch,bridge in H |- *.
 destruct (joins (encode p) (rightWire ps)) eqn:J.
 - destruct n as [|n];[destruct (encode p);[contradiction|inversion H]|].
   rewrite (@take_one _ _ n _ _ _ N E).
   pose proof (@remaining _ _ _ N H) as R.
   destruct n as [|n];[inversion R|].
   rewrite (@take_one _ _ n separator (rightWire ps) comment ltac:(discriminate) (silent _ _ _)).
   rewrite IH;[reflexivity|exact (@remaining separator _ n ltac:(discriminate) R)].
 - destruct n as [|n];[destruct (encode p);[contradiction|inversion H]|].
   rewrite (@take_one _ _ n _ _ _ N E),IH;[reflexivity|exact (@remaining _ _ _ N H)].
Qed.
Lemma row_events refs parts : tokens refs (serialized parts)=events parts.
Proof.
 unfold serialized,tokens. rewrite left_writer. apply lex_events. constructor.
Qed.
Lemma raw_parts parts : flat_map slice (events parts)=serialized parts.
Proof.
 rewrite <-(row_events [] parts). apply lex_exact.
Qed.
Lemma as_right parts : serialized parts=rightWire parts.
Proof. unfold serialized. now rewrite left_writer. Qed.
Lemma nonempty p ps : rightWire (p::ps)<>[].
Proof.
 pose proof (proj1 (read_one [] None p [])) as N. cbn [rightWire].
 unfold stitch. destruct (encode p);[contradiction|now destruct (joins _ _)].
Qed.

Lemma join_events l r :
 events (l++r)=events l++bridge (serialized l) (serialized r)++events r.
Proof.
 induction l as [|p ps IH];[reflexivity|].
 destruct ps as [|q t].
 - change (serialized [p]) with (encode p). rewrite as_right.
   cbn [app events rightWire]. unfold bridge. rewrite (join_edges _ []).
   destruct (ends (encode p));reflexivity.

 - change (events ((p::q::t)++r)) with
    (typed p::bridge (encode p) (rightWire ((q::t)++r))++events ((q::t)++r)).
   change (events (p::q::t)) with (typed p::bridge (encode p) (rightWire (q::t))++events (q::t)).
   rewrite <- (as_right ((q::t)++r)),append_parts,IH,<- (as_right (q::t)).
   assert (N:serialized (q::t)<>[]) by (rewrite as_right;apply nonempty).
   assert (U:serialized (p::q::t)=stitch (encode p) (serialized (q::t))) by now rewrite !as_right.
   rewrite U. unfold bridge. rewrite !join_edges.
   assert (B:begins (stitch (serialized (q::t)) (serialized r))=begins (serialized (q::t))).
   { unfold stitch. destruct (joins _ _);now apply head_append. }
   assert (Z:ends (stitch (encode p) (serialized (q::t)))=ends (serialized (q::t))).
   { unfold stitch. destruct (joins _ _);[rewrite tail_append|];try apply tail_append;
     try assumption;discriminate. }
   rewrite B,Z. cbn [app]. now rewrite app_assoc.
Qed.

Fixpoint spans base (ts:list Token) : CodeEdges :=
 match ts with
 | []=>[]
 | t::rest=>let stop:=base+length (slice t) in
    let later:=spans stop rest in
    match instruction t with CodeRun _=>(base,stop)::later | _=>later end
 end.
Definition extent ts := length (flat_map slice ts).
Lemma ext_join l r : extent (l++r)=extent l+extent r.
Proof.
 unfold extent. rewrite DelimiterCuts.join_slices. apply length_app.
Qed.
Lemma ext_events l : extent (events l)=length (serialized l).
Proof. unfold extent. now rewrite raw_parts. Qed.
Lemma after_prefix l r open offset : forall base,
 atEdge open offset (spans (base+extent l) r)=true ->
 atEdge open offset (spans base (l++r))=true.
Proof.
 induction l as [|t l IH];intros base H.
 - change (base+extent []) with (base+0) in H. now rewrite <-plus_n_O in H.
 - unfold extent in H. cbn [flat_map] in H. rewrite length_app,assoc in H.
   specialize (IH _ H). cbn [app spans]. destruct (instruction t);try assumption.
   cbn [atEdge]. now rewrite IH;destruct (Nat.eqb _ _).
Qed.
Lemma end_before pre a s rest :
 atEdge false (length (serialized (pre++[Snippet a s])))
    (spans 0 (events ((pre++[Snippet a s])++rest)))=true.
Proof.
 rewrite join_events. rewrite <-ext_events,join_events.
 rewrite app_assoc,<-app_assoc.
 set (head:=events pre++bridge (serialized pre) (serialized [Snippet a s])).
 assert (T:events [Snippet a s]=[typed (Snippet a s)]) by
  (cbn [events rightWire];unfold bridge;rewrite join_edges;now destruct (ends _)).
 rewrite T.
 rewrite (app_assoc (events pre)).
 fold head. rewrite ext_join,typed_code,<-app_assoc.
 apply after_prefix. cbn [app Nat.add spans atEdge instruction slice].
 unfold extent. cbn [flat_map slice]. rewrite ScopeBoundaries.append_nil. now rewrite MathScope.eq_refl_nat.
Qed.
Lemma start_after pre a s rest :
 let r:=Snippet a s::rest in
 atEdge true (length (serialized (pre++r))-length (serialized r))
    (spans 0 (events (pre++r)))=true.
Proof.
 intro r. rewrite <-!ext_events,join_events.
 rewrite app_assoc,ext_join,Restriction.cancel_end.
 apply after_prefix. unfold r. cbn [events]. rewrite typed_code.
 cbn [spans atEdge instruction Nat.add]. now rewrite MathScope.eq_refl_nat.
Qed.

Lemma close_tail pre a s :
 ends (serialized (pre++[Snippet a s]))=true.
Proof.
 rewrite append_parts. change (serialized [Snippet a s]) with (writeCode a s).
 assert (N:writeCode a s<>[]) by (unfold writeCode,fence;now destruct (SourceLex.any _ _)).
 unfold stitch. destruct (joins _ _).
 - rewrite tail_append,tail_append;[apply code_end|exact N|discriminate].
 - rewrite tail_append;[apply code_end|exact N].
Qed.
Lemma open_head a s post : begins (serialized (Snippet a s::post))=true.
Proof.
 rewrite as_right. cbn [rightWire]. unfold stitch. destruct (joins _ _);
   cbn [encode];unfold writeCode,fence;now destruct (SourceLex.any _ _).
Qed.

(* The two row-local observations are the raw code spans obtained by
   the source projection. There is no premise that an endpoint exists. *)
Theorem exposed_deletion refs pre post a s b t middle :
 let l:=pre++[Snippet a s] in let r:=Snippet b t::post in
 let source:=serialized (l++middle++r) in
 let edges:=spans 0 (tokens refs source) in
 let low:=length (serialized l) in let high:=length source-length (serialized r) in
 let old:=CodeSeam.replacement (serialized l) (serialized middle) (serialized r) in
 let inserted:=emptyWrite false low high (serialized l) (serialized r) low high edges edges in
 let result:=splice source low (length old) inserted in
 inserted=separator /\ result=serialized (l++r) /\
 decodeSequence refs result=map logical (l++r) /\
 splice result low (length inserted) old=source.
Proof.
 intros l r source edges low high old inserted result.
 assert (L:atEdge false low edges=true).
 { unfold edges,source. rewrite row_events. apply end_before. }
 assert (R:atEdge true high edges=true).
 { unfold edges,high,source. rewrite row_events,app_assoc. apply start_after. }
 assert (J:joins (serialized l) (serialized r)=true).
 { rewrite join_edges. unfold l,r. now rewrite close_tail,open_head. }
 assert (A:source=serialized l++old++serialized r) by apply three.
 assert (N:old<>[]).
 { unfold old,CodeSeam.replacement. destruct (serialized middle) as [|x xs].
   - unfold boundary. now rewrite J.
   - destruct (boundary _ _);discriminate. }
 assert (H:low<high).
 { unfold low,high. rewrite A,app_assoc,length_app,Restriction.cancel_end,length_app.
   destruct old as [|v vs];[contradiction|].
   cbn [length]. rewrite <-plus_n_Sm. apply le_n_S,plus_left. }
 assert (I:inserted=separator).
 { unfold inserted,emptyWrite. apply Balance.le_bool in H. change (Nat.ltb low high=true) in H.
   now rewrite H,J,L,R. }
 assert (P:result=serialized (l++r)).
 { unfold result,low. rewrite I,A,write_exact,append_parts. unfold stitch. now rewrite J. }
 split;[exact I|]. split;[exact P|]. split.
 - rewrite P. apply complete_stream.
 - unfold result,low. rewrite A. apply write_inverse.
Qed.
Theorem no_invented_seam verbatim a z l r x y left right :
 (atEdge false x left=false \/ atEdge true y right=false \/ verbatim=true) ->
 emptyWrite verbatim a z l r x y left right=[].
Proof.
 unfold emptyWrite. intros [X|[Y|V]];[rewrite X|rewrite Y|now rewrite V];
 destruct verbatim,(andb (Nat.ltb a z) (joins l r)),(atEdge false x left);reflexivity.
Qed.
Print Assumptions exposed_deletion.
Print Assumptions no_invented_seam.

(* Both queries now use absolute positions in the very same map. No
   second scan starting with an empty list/fence context is involved. *)
Lemma edge_witness ts : forall base opener at_,
 atEdge opener at_ (spans base ts)=true ->
 exists pre raw text post,ts=pre++tokenAt raw (CodeRun text)::post /\
 at_=(if opener then base+extent pre else base+extent pre+length raw).
Proof.
 induction ts as [|[raw op] t IH];intros base opener pos H;[discriminate|].
 assert (T:atEdge opener pos (spans (base+length raw) t)=true ->
  exists l w s r,tokenAt raw op::t=l++tokenAt w (CodeRun s)::r /\
   pos=(if opener then base+extent l else base+extent l+length w)).
 { intro A. destruct (IH _ _ _ A) as [l [w [s [r [E K]]]]].
   exists (tokenAt raw op::l),w,s,r. split;[cbn [app];now f_equal|].
   unfold extent in *. cbn [flat_map slice]. now rewrite length_app,StringEditor.assoc. }
 cbn [spans instruction slice] in H. destruct op;try now apply T.
 cbn [atEdge] in H. destruct (Nat.eqb _ _) eqn:E;[|now apply T].
 apply eqb_true in E. exists [],raw,literal,t. split;[reflexivity|].
 unfold extent. cbn. rewrite <-plus_n_O. now destruct opener.
Qed.
Definition located_code refs raw pos opener:=
 exists pre w s post,
 tokens refs raw=pre++tokenAt w (CodeRun s)::post /\
 pos=(if opener:bool then extent pre else extent pre+length w) /\
 DelimiterCuts.complete (LocationLoop.object (extent pre) (extent pre+length w))
  raw (flat_map slice pre) w (flat_map slice post).
Theorem same_index refs raw a z verbatim :
 let seen:=spans 0 (tokens refs raw) in
 let inserted:=emptyWrite verbatim a z (firstn a raw) (skipn z raw) a z seen seen in
 inserted<>[] ->
 a<z /\ located_code refs raw a false /\ located_code refs raw z true.
Proof.
 intros seen inserted N. unfold inserted,emptyWrite in N.
 destruct verbatim;[contradiction|]. destruct (andb _ _) eqn:E;[|contradiction].
 apply Damage.andb_iff in E as [L R]. apply Damage.andb_iff in L as [A _].
 apply Damage.andb_iff in R as [P Q]. split;[apply Balance.le_bool,A|].
 split;[destruct (@edge_witness _ _ _ _ P) as [l [x [s [t [H K]]]]]
       |destruct (@edge_witness _ _ _ _ Q) as [l [x [s [t [H K]]]]]];
    exists l,x,s,t;split;[exact H|split;[exact K|]|exact H|split;[exact K|]];
    exact (@DelimiterCuts.every_token refs raw l (tokenAt x (CodeRun s)) t [] H).
Qed.
Print Assumptions same_index.
