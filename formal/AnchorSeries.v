(* The writer flushes on a change of destination or title. An empty
   destination is distinguishable from an ordinary text fragment. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rank SourceLex SourceMarkup
 AnchorWireProgram AnchorObjects AnchorStream CodeStream ImageTarget.
Set Implicit Arguments.

Theorem active_empty anchor specified : linked true anchor specified=true <->
 anchor=true /\ specified=true.
Proof. destruct anchor,specified;intuition discriminate. Qed.
Theorem switch_exact old new samePath sameTitle :
 unchanged old new samePath sameTitle=true <->
 old=new /\ (new=true -> samePath=true /\ sameTitle=true).
Proof. destruct old,new,samePath,sameTitle;intuition discriminate. Qed.

Record Link := link { path:Text; title:Text; items:list Element }.
Definition raw x := write (path x) (title x) (items x).
Definition key x := (path x,title x,map expected (items x)).
Definition wire (xs:list Link) := flat_map raw xs.
Definition render refs (t:Token) :=
 match instruction t with
 | LinkText label url caption=>Some (url,caption,flat_map readValue (tokens refs label))
 | _=>None end.
Definition readAll refs s := map (render refs) (tokens refs s).
Lemma one refs prior x tail :
 nextToken refs prior (raw x++tail)=take (length (raw x))
   (LinkText (assemble (items x)) (path x) (title x)).
Proof. unfold raw,write. rewrite forward. apply decode_outer,safe_sequence. Qed.
Lemma raw_nonempty x : raw x<>[].
Proof. discriminate. Qed.
Lemma chain refs xs : forall prior n,length (wire xs)<=n ->
 map (render refs) (lex n refs prior (wire xs))=map (fun x=>Some (key x)) xs.
Proof.
 induction xs as [|x xs IH];intros prior n H;[now destruct n|].
 change (wire (x::xs)) with (raw x++wire xs) in H |- *.
 destruct n as [|n].
 - pose proof (@raw_nonempty x). destruct (raw x);[contradiction|inversion H].
 - rewrite (@take_one _ _ n _ _ _ (@raw_nonempty x) (one refs prior x (wire xs))).
   cbn [map render instruction]. rewrite IH;[|exact (@remaining _ _ _ (@raw_nonempty x) H)].
   unfold tokens. now rewrite sequence_lex by constructor.
Qed.
Theorem all_links refs xs :
 readAll refs (wire xs)=map (fun x=>Some (key x)) xs.
Proof. apply chain,le_n. Qed.
Lemma wire_app l r : wire (l++r)=wire l++wire r.
Proof.
 induction l as [|x l IH];[reflexivity|].
 unfold wire in *. cbn [app flat_map]. now rewrite IH,app_assoc.
Qed.

(* No target or caption outside this range is silently repurposed.
   This includes deletion and two adjacent occurrences of the same URL. *)
Theorem replace_links refs pre old post fresh :
 let source:=wire (pre++old++post) in let lo:=length (wire pre) in
 let result:=splice source lo (length (wire old)) (wire fresh) in
 result=wire pre++wire fresh++wire post /\
 readAll refs result=map (fun x=>Some (key x)) (pre++fresh++post) /\
 splice result lo (length (wire fresh)) (wire old)=source /\
 readAll refs (splice result lo (length (wire fresh)) (wire old))=
   map (fun x=>Some (key x)) (pre++old++post).
Proof.
 cbn zeta. rewrite !wire_app,!write_exact.
 split;[reflexivity|]. rewrite <-!wire_app.
 split;[apply all_links|]. split;[reflexivity|apply all_links].
Qed.

(* A literal '!' followed by a link must never introduce an image.
   Only the comment is discarded. The inner label is still parsed from
   the complete raw input, with no externally chosen offset. *)
Theorem literal_bang refs prior label url caption tail :
 let appended:=attachLink [33] (appendAll [] label) url caption in
 let action:=LinkText (assemble label) url caption in
 nextToken refs prior (appended++tail)=take 1 (TextRun [33]) /\
 nextToken refs (Some 33) (skipn 1 (appended++tail))=take (length separator) comment /\
 nextToken refs (Some 62) (skipn (S (length separator)) (appended++tail))=
    take (length (write url caption label)) action.
Proof.
 cbn zeta. split;[reflexivity|]. split;[reflexivity|].
 change (nextToken refs (Some 62) (write url caption label++tail)=
          take (length (write url caption label)) (LinkText (assemble label) url caption)).
 exact (one refs (Some 62) (link url caption label) tail).
Qed.
Print Assumptions replace_links.
Print Assumptions literal_bang.
