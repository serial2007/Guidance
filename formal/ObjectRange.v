(* A bare run of inline objects. The occurrence count is the clipped
   UTF-16 length of the fragment. An arbitrary number of consecutive
   equal objects may have been coalesced by the document. Link, ruby
   and explicit CSS wrappers are processed by the enclosing writers. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Selection Restriction Damage SourceLex SourceMarkup ObjectStream ObjectBinding
 RecoveryPath CellSpellingProgram CellSpelling FormulaWriterProgram.
Require ScopeBoundaries CodeStream ObjectRuns ObjectOccurrences CodeIndex
 RecoveryTotal QtSlices SeamReparse.

(* Distinct observed fields. The protected mode and cell flag are inputs
   to the writer only. Neither is passed to the parser. *)
Record Properties:=properties {
 displayOf:bool; ownLine:bool; sourceTex:Text;
 anchor:bool; cssEmpty:bool; axes:nat; wide:nat; tall:nat; url:Text; label:Text; caption:Text; rotation:bool
}.
Definition object cell pure f a :=
 if formula f then
   Math (displayOf a) (andb (andb (displayOf a) (negb cell)) (ownLine a))
     (PayloadProgram.collisions cell false (sourceTex a)) (sourceTex a)
 else Image cell pure (axes a) (wide a) (tall a) (url a) (label a) (caption a) (rotation a).
Definition eligible f :=andb (negb (reading f)) (image f).
Lemma selected_dispatch f : eligible f=true ->
 dispatch f=if formula f then TeX else Picture.
Proof. unfold eligible,dispatch. now destruct (reading f),(image f). Qed.

Definition repeatWire i n:=flat_map ObjectStream.emit (ObjectRuns.repeat i n).
Definition clipped start stop base (x:Fragment) :=
 let a:=Nat.max start base in let z:=Nat.min stop (base+length (snd x)) in
 if Nat.ltb a z then firstn (z-a) (skipn (a-base) (snd x)) else [].
Fixpoint gather cell pure (read:Meta->Properties) start stop base (runs:list Fragment):option Text :=
 match runs with
 | []=>Some []
 | (f,s)::t=>
   let part:=clipped start stop base (f,s) in
   match gather cell pure read start stop (base+length s) t with
   | None=>None
   | Some rest=>if Nat.eqb (length part) 0 then Some rest else
     if eligible f then Some (repeatWire (object cell pure f (read f)) (length part)++rest)
     else None
   end
 end.
Definition items cell pure read (xs:list Atom):=
 map (fun q=>object cell pure (fst q) (read (fst q))) xs.
Lemma constant_slots cell pure read f s :
 items cell pure read (map (tag f) s)=ObjectRuns.repeat (object cell pure f (read f)) (length s).
Proof. unfold items. induction s;[reflexivity|]. cbn [map length ObjectRuns.repeat items]. now rewrite IHs. Qed.
Lemma clip_literal start stop base f s :
 clip start stop base (f,s)=map (tag f) (clipped start stop base (f,s)).
Proof.
 unfold clip,clipped. cbn [fst snd]. now destruct (Nat.ltb _ _).
Qed.
Lemma join_wire a b :ObjectStream.wire (a++b)=ObjectStream.wire a++ObjectStream.wire b.
Proof.
 unfold ObjectStream.wire. induction a;[reflexivity|]. cbn [ObjectStream.wire app flat_map] in *. now rewrite IHa,app_assoc.
Qed.
Theorem gathered cell pure read start stop runs :forall base spelling,
 gather cell pure read start stop base runs=Some spelling ->
 spelling=ObjectStream.wire (items cell pure read (emitRange start stop base runs)).
Proof.
 induction runs as [|[f s] t IH];intros base spelling H;[now injection H|].
 cbn [gather] in H.
 destruct (gather _ _ _ _ _ _ _) as [rest|] eqn:R;[|discriminate].
 cbn [emitRange snd]. rewrite clip_literal. unfold items. rewrite QtSlices.mapped_join.
 fold (items cell pure read (map (tag f) (clipped start stop base (f,s)))).
 rewrite constant_slots,join_wire.
 rewrite (IH _ _ R) in H.
 destruct (length (clipped _ _ _ _)) as [|n];[now injection H|].
 cbn [Nat.eqb] in H. destruct (eligible f);[now injection H|discriminate].
Qed.

Theorem clipped_stream cell pure read start stop base runs spelling :
 gather cell pure read start stop base runs=Some spelling ->
 let actual:=interval (start-base) (stop-base) (all runs) in
 let chosen:=items cell pure read actual in
 (forall refs,map ObjectStream.observe (tokens refs spelling)=map expected chosen) /\
 (forall refs,readObjects refs spelling=map (fun x=>Some (wanted x)) chosen) /\
 length chosen=length actual.
Proof.
 intros H actual chosen. pose proof (gathered _ _ _ _ _ _ _ _ H) as D.
 rewrite exact_fragments in D. change (spelling=ObjectStream.wire chosen) in D.
 rewrite D. split;[intros;apply full_stream|]. split;[intros;apply all_payloads|].
 apply ScopeBoundaries.map_length.
Qed.
Print Assumptions clipped_stream.

(* The two optional comments inserted by isolateCellMarkup are
   lexical barriers, not objects. Their visibility is decided by the
   decoder on the full concatenation, including neighbouring objects. *)
Definition decoded ts :=
 flat_map (fun t=>match identityOf t with Some k=>[k] | None=>[] end) ts.
Definition barrier flag:=if flag:bool then CodeStream.separator else [].
Lemma factor_slots refs xs tail : forall n prior,
 length (ObjectStream.wire xs++tail)<=n ->
 exists fuel state,length tail<=fuel /\
 decoded (lex n refs prior (ObjectStream.wire xs++tail))=
 map wanted xs++decoded (lex fuel refs state tail).
Proof.
 induction xs as [|x xs IH];intros n prior H;[exists n,prior;auto|].
 destruct (exact_item x) as [N [a [K A]]].
 change (ObjectStream.wire (x::xs)) with (emit x++ObjectStream.wire xs) in *.
 rewrite <-app_assoc in H|-*. destruct n as [|n];[destruct (emit x);[contradiction|inversion H]|].
 pose proof (@CodeStream.remaining _ _ _ N H) as Left.
 destruct (IH n (Some (MathProgram.peek (reverseText (emit x)))) Left) as [fuel [state [F W]]].
 exists fuel,state. split;[exact F|].
 rewrite (@CodeStream.take_one _ _ _ _ _ _ N (A refs prior _)).
 unfold decoded in *. cbn [flat_map map]. now rewrite K,W.
Qed.
Lemma silent_cut refs tail flag : forall n prior,
 length (barrier flag++tail)<=n ->
 exists fuel state,length tail<=fuel /\
 decoded (lex n refs prior (barrier flag++tail))=decoded (lex fuel refs state tail).
Proof.
 destruct flag;intros n prior H;[|exists n,prior;auto].
 destruct n as [|n];[inversion H|].
 exists n,(Some (MathProgram.peek (reverseText CodeStream.separator))). split.
 - exact (@CodeStream.remaining CodeStream.separator tail n ltac:(discriminate) H).
 - unfold barrier. rewrite (@CodeStream.take_one refs prior n CodeStream.separator tail CodeStream.comment
               ltac:(discriminate) (CodeStream.silent refs prior tail)). reflexivity.
Qed.
Theorem joined refs l before xs after r :
 let s:=ObjectStream.wire l++barrier before++ObjectStream.wire xs++barrier after++ObjectStream.wire r in
 decoded (tokens refs s)=map wanted l++map wanted xs++map wanted r.
Proof.
 intro s. unfold tokens.
 destruct (factor_slots refs l _ (length s) None (le_n (length s))) as [n [ctx [N E]]].
 destruct (silent_cut refs _ before n ctx N) as [m [prior [M F]]].
 destruct (factor_slots refs xs _ m prior M) as [k [p [K G]]].
 destruct (silent_cut refs _ after k p K) as [j [q [J D]]].
 pose proof (factor_slots refs r [] j q) as Last. rewrite ScopeBoundaries.append_nil in Last.
 destruct (Last J) as [u [v [_ Z]]].
 assert (B:lex u refs v []=[]) by now destruct u.
 unfold s in E|-*. rewrite E,F,G,D,Z,B. cbn [decoded flat_map]. now rewrite ScopeBoundaries.append_nil.
Qed.
Print Assumptions joined.

Require MathScope ImageLabelProgram CellEdges CellFieldProgram.
Definition framed s:=exists a z mid,s=a::mid++[z] /\
 white a=false /\ white z=false /\ Nat.eqb a 91=false /\ Nat.eqb a 45=false.
Lemma edges item:framed (emit item).
Proof.
 destruct item as [display separate forced tex|cell pure axes w h path alt title metadata].
 - cbn [emit]. unfold spell,candidate. destruct (choice _ _ _ _) as [d body].
   destruct d,display;cbn [MathScope.beginToken MathScope.endToken app];
   unfold framed.
   + exists 36,36,(36::body++[36]). split;[cbn [app];rewrite <-app_assoc;reflexivity|now repeat split].
   + exists 36,36,body. repeat split.
   + exists 92,93,(91::body++[92]). split;[cbn [app];rewrite <-app_assoc;reflexivity|now repeat split].
   + exists 92,41,(40::body++[92]). split;[cbn [app];rewrite <-app_assoc;reflexivity|now repeat split].
 - pose proof (proj1 (exact_item (Image cell pure axes w h path alt title metadata))) as N.
   cbn [emit] in N|-*. destruct (ImageLabelProgram.printAlt _ _ _ _ _ _) as [tag|];[|contradiction].
   unfold ImageLabelProgram.imageWire. cbn [app].
   exists 33,41,(91::tag++93::40::LinkWireProgram.linkTarget path title metadata).
   split;[cbn [app];now rewrite <-app_assoc|now repeat split].
Qed.
Lemma both a b : framed a ->framed b -> framed (a++b).
Proof.
 intros [h [x [l [-> [A [_ K]]]]]] [y [z [r [-> [_ [Z _]]]]]].
 exists h,z,((l++[x])++y::r). split;[now rewrite <-app_assoc|auto].
Qed.
Lemma enclosing xs : ObjectStream.wire xs=[] \/ framed (ObjectStream.wire xs).
Proof.
 induction xs as [|x xs IH];[now left|].
 right. change (framed (emit x++ObjectStream.wire xs)).
 destruct IH as [E|E];[now rewrite E,ScopeBoundaries.append_nil;apply edges|now apply both;[apply edges|]].
Qed.
Theorem full_cell xs :
 let wire:=ObjectStream.wire xs in
 CellFieldProgram.withoutPadding (CellFieldProgram.finish false wire)=wire.
Proof.
 intro wire. unfold CellFieldProgram.finish,CellFieldProgram.distinguish.
 rewrite CellEdges.padding_exact. destruct (enclosing xs) as [E|[a [z [mid [E [L [R [N M]]]]]]]];
 unfold wire;rewrite E;[reflexivity|].
 rewrite CellEdges.non_task by assumption.
 change (CellFieldProgram.finishEdges (a::mid++[z])=a::mid++[z]).
 rewrite CellEdges.interior. unfold CellFieldProgram.protected. now rewrite L,R.
Qed.
Print Assumptions full_cell.
