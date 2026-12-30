(* Authored cell paragraphs have different physical and projected lengths.
   The visible strings can contain any number of inline objects, markup
   can have any size, and adjacent paragraphs can be identical. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit
  FieldProgram TableInput InlineProgram InlineScope CellParagraphProgram.
Set Implicit Arguments.

(* A second opener of the same width is not a closer across a paragraph
   edge when it already owns its partner in the following paragraph. *)
Theorem closer_local id width endAt later :
  endpoint id width (tick width endAt id::later)=endAt.
Proof.
  unfold endpoint. cbn [byWidth CellParagraphProgram.width past para].
  rewrite !self_equal. reflexivity.
Qed.
Theorem complete_peer id other n stop stop2 later :
  other<>id ->
  endpoint id n (tick n stop other::tick n stop2 other::later)=0 /\
  endpoint other n (tick n stop2 other::later)=stop2.
Proof.
  intro H. split;[|apply closer_local].
  unfold endpoint. cbn [byWidth CellParagraphProgram.width para past].
  rewrite !self_equal. cbn [para past].
  destruct (Nat.eqb other id) eqn:E;[apply eqb_true in E;contradiction|reflexivity].
Qed.
Theorem quoted_entity id other n payload rest i :
  let next:=fun at_=>if Nat.eqb at_ i
       then endpoint id n [tick n (S i+length payload) other] else 0 in
  paragraphCuts (96::payload++rest) i 0 next =
  paragraphCuts rest (length payload+S i) 0 next.
Proof.
  intro next. apply code_protects_inner_marker. unfold next,endpoint.
  cbn [byWidth CellParagraphProgram.width para past]. rewrite !self_equal.
  cbn [para past]. now destruct (Nat.eqb other id).
Qed.

(* Each element below is already a physical paragraph of the captured
   display string. No assumption about the contents of its source. *)
Record Display := display { ink:Text; physicalLine:feeds ink=0 }.
Definition beforeInk (rows:list Display) := flat_map (fun r=>ink r++[LF]) rows.
Definition afterInk (rows:list Display) := flat_map (fun r=>LF::ink r) rows.
Definition beforeRaw (rows:list Text) := flat_map (fun r=>r++paragraph) rows.
Definition afterRaw (rows:list Text) := flat_map (fun r=>paragraph++r) rows.
Lemma feeds_app a b : feeds (a++b)=feeds a+feeds b.
Proof.
  induction a as [|x a IH];[reflexivity|].
  cbn [app feeds]. rewrite IH. now destruct (Nat.eqb x LF).
Qed.
Lemma rank_before xs : feeds (beforeInk xs)=length xs.
Proof.
  induction xs as [|x xs IH];[reflexivity|].
  change (feeds ((ink x++[LF])++beforeInk xs)=S (length xs)).
  now rewrite !feeds_app,physicalLine,IH.
Qed.
Lemma rank_after xs : feeds (afterInk xs)=length xs.
Proof.
  induction xs as [|x xs IH];[reflexivity|].
  change (feeds ((LF::ink x)++afterInk xs)=S (length xs)).
  rewrite feeds_app,IH. cbn [feeds]. now rewrite physicalLine.
Qed.
Lemma left_walk xs ys pos start :
  lastStart (xs++ys) pos start =
    lastStart ys (pos+length xs) (lastStart xs pos start).
Proof.
  revert pos start. induction xs as [|x xs IH];intros pos start.
  - now rewrite <-plus_n_O.
  - cbn [app lastStart length]. now rewrite IH,<-plus_n_Sm.
Qed.
Lemma anchor rows : forall pos start,
  lastStart (beforeInk rows) pos start=
     match rows with []=>start | _=>pos+length (beforeInk rows) end.
Proof.
  induction rows as [|x rows IH];intros pos start;[reflexivity|].
  change (lastStart ((ink x++[LF])++beforeInk rows) pos start =
          pos+length ((ink x++[LF])++beforeInk rows)).
  rewrite <-app_assoc,left_walk,length_app,assoc. cbn [app lastStart length].
  rewrite IH,<-plus_n_Sm. destruct rows;[now rewrite <-plus_n_O|reflexivity].
Qed.
Lemma stay xs : feeds xs=0 -> forall pos start, lastStart xs pos start=start.
Proof.
  induction xs as [|x xs IH];[reflexivity|].
  cbn [feeds lastStart]. destruct (Nat.eqb x LF);[discriminate|auto].
Qed.
Lemma finish xs : feeds xs=0 -> forall pos rest,
  nextStop (xs++afterInk rest) pos=pos+length xs.
Proof.
  induction xs as [|x xs IH].
  - intros _ pos [|r rs];now rewrite <-plus_n_O.
  - cbn [app feeds nextStop length]. destruct (Nat.eqb x LF);[discriminate|].
    intros E pos rest. now rewrite IH,<-plus_n_Sm.
Qed.
Lemma physical_offset earlier : forall current later start,
  interval (earlier++current::later) (length earlier) start =
    let pos:=start+length (beforeRaw earlier) in Some (pos,pos+length current).
Proof.
  induction earlier as [|x earlier IH];intros current later start.
  - cbn. now rewrite <-plus_n_O.
  - cbn [app length interval]. rewrite IH. unfold beforeRaw.
    cbn [flat_map]. now rewrite !length_app,!assoc.
Qed.

(* No assumed target index or source offset. A point at either endpoint,
   including the only point of an empty paragraph, has one source owner. *)
Theorem at_point (a b:list Display) (l r:list Text) x y raw :
  length a=length l -> length b=length r ->
  let prefix:=beforeInk a in
  let suffix:=afterInk b in
  let body:=(prefix++ink x)++ink y++suffix in
  let p:=length prefix in
  let q:=length (beforeRaw l) in
  paragraphAt body (l++raw::r) (length (prefix++ink x)) =
    Some (p,p+length (ink x)+length (ink y),(q,q+length raw)).
Proof.
  intros A B prefix suffix body p q.
  assert (N:feeds body+1=length (l++raw::r)).
  { unfold body,prefix,suffix. rewrite !feeds_app,rank_before,rank_after,!physicalLine,A,B,length_app.
    cbn [length]. rewrite <-plus_n_O,<-assoc. rewrite comm with (a:=length r).
    now rewrite <-plus_n_Sm. }
  unfold paragraphAt. rewrite N,self_equal.
  unfold body. rewrite keep_prefix,drop_prefix.
  rewrite feeds_app,physicalLine,<-plus_n_O.
  unfold prefix,suffix,p,q. rewrite rank_before,A,physical_offset.
  rewrite left_walk,stay by apply physicalLine.
  rewrite anchor,finish by apply physicalLine.
  rewrite length_app. cbn [Nat.add]. now destruct a.
Qed.
Print Assumptions complete_peer.
Print Assumptions quoted_entity.
Print Assumptions at_point.

Require Import MiddleProgram Middle.
(* RangeBuilder::middle may trim a shared prefix or suffix of the
   paragraph. Lift its actual four coordinates into the entire document.
   Neither the length of earlier glyphs nor any later separator enters
   the changed range. *)
Definition issue (left old right value:Text) :=
  let '(a,n,x,k):=middle old value in
  splice (left++old++right) (length left+a) n (selected value x k).
Theorem inside_paragraph left old right value :
  issue left old right value=left++value++right.
Proof.
  pose proof (splits old value) as E.
  destruct (spell old value) as [[[p q] t] z].
  destruct E as [A [B C]]. unfold issue. rewrite C,A,B,copy_exact.
  rewrite <-length_app, <-!app_assoc, !(app_assoc left p). now rewrite write_exact.
Qed.
Theorem multi_repair a b l r x y old value prefix suffix cuts :
  length a=length l -> length b=length r ->
  let left:=prefix++beforeRaw l in let right:=afterRaw r++suffix in
  let face:=(beforeInk a++ink x)++ink y++afterInk b in
  let point:=length (beforeInk a++ink x) in
  let updated:=issue left old right (encode value) in
  exists f z q,
    paragraphAt face (l++old::r) point=Some (f,z,(q,q+length old)) /\
    length prefix+q=length left /\
    updated=left++encode value++right /\
    reopenField (selected (readFile (pieces cuts updated)) (length left) (length (encode value)))=value /\
    issue left (encode value) right old=left++old++right.
Proof.
  intros A B left right face point updated.
  exists (length (beforeInk a)),(length (beforeInk a)+length (ink x)+length (ink y)),
         (length (beforeRaw l)).
  split;[exact (at_point a b l r x y old A B)|].
  unfold updated,left. rewrite length_app,read_pieces,!inside_paragraph.
  rewrite <-length_app,copy_exact,literal_roundtrip. repeat split.
Qed.
Print Assumptions multi_repair.
