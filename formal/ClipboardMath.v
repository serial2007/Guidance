(* The grant authorizes a detached fragment. Cut it from right to left
   so each offset still refers to the observed block. An image occupies
   one UTF-16 column regardless of the length of its authored TeX. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering NativeEdit StringEditor Rank Balance Bridge
 Selection Restriction Damage ScopeBoundaries SourceLex SourceMarkup MathProgram
 FormulaWriterProgram FormulaReceiptsProgram PasteFormulaKernel WebFormulaProgram.
Require PasteInput FormulaEdges FormulaReceipts InlineScope.
Set Implicit Arguments.

Theorem grid_precedence md defaultMode offered img realGrid emptyView plainEmpty other math looks carrier code :
 route false md defaultMode offered img true realGrid emptyView plainEmpty other math looks carrier code=
 if andb offered realGrid then Supplied else ImportGrid.
Proof.
 unfold route,prefer.
 rewrite PasteInput.parsed_grid by (destruct md;auto).
 now destruct img,emptyView,offered,realGrid.
Qed.
Theorem no_preview onlyImage : pixels true onlyImage=false.
Proof. reflexivity. Qed.
Theorem fresh_lane code mono picture verbatim same :
 convert code mono picture verbatim same=true <->
 code=false /\ mono=false /\ picture=false /\ verbatim=false /\ same=true.
Proof. unfold convert,lane. rewrite !andb_iff. destruct code,mono,picture,verbatim;intuition discriminate. Qed.
Theorem single_carrier valid known renderer n :
 owner valid known renderer n=true <->
 valid=true /\ ((known=true /\ n<=1) \/ (renderer=true /\ n=1)).
Proof.
 unfold owner,PasteFormulaKernel.replace. rewrite andb_iff.
 assert (D:forall a b,orb a b=true <-> a=true \/ b=true) by (intros [] [];intuition discriminate).
 assert (N:Nat.eqb n 1=true <-> n=1) by (split;[apply eqb_true|intros ->;reflexivity]).
 now rewrite D,!andb_iff,<-le_bool,N.
Qed.

(* Emission depends only on the observed TeX and display bit. The
   verification does not assume an SVG was produced. *)
Theorem write_formula refs prior v rest :
 nextToken refs prior (render v++rest)=
 take (length (render v)) (Equation (display v) (body v)).
Proof. apply FormulaEdges.authored_pair. Qed.
Theorem observe_and_write xs r base p refs prior suffix :
 issue (InlineScope.originalUnits xs) (InlineScope.shielded xs)=Some r ->
 let x:=materialize base p r in
 exists d raw tail,
  InlineScope.originalUnits xs=candidate d (displayed r) raw++tail /\
  lo x=base+p /\ hi x=base+p+length (candidate d (displayed r) raw) /\
  nextToken refs prior (render (tex x)++suffix)=
    take (length (render (tex x))) (Equation (displayed r) (decodePayload (trim raw))).
Proof.
 intros E x. destruct (FormulaReceipts.receipt_owner xs E) as [d [m [q [raw [rest [tail [_ [O [_ [_ [_ R]]]]]]]]]]].
 subst r. exists d,raw,tail. split;[exact O|]. split;[reflexivity|]. split.
 - unfold x,materialize. cbn [hi width displayed]. apply assoc.
 - exact (@write_formula refs prior (tex x) suffix).
Qed.

(* The source of one occurrence is literal delimiter text, or a single
   image slot created from an explicit HTML source. Cell markers and
   unrelated pictures can occur only outside a cut. *)
Inductive Part :=
 | Keep (a:Atom)
 | Explicit (key:nat) (v:Value)
 | Delimited (d m:bool) (raw:Text).
Definition incoming a:=match a with
 | Keep x=>[x] | Explicit k _=>[Picture k]
 | Delimited d m s=>map Glyph (candidate d m s) end.
Definition valueOf a:=match a with
 | Keep _=>None | Explicit _ v=>Some v
 | Delimited _ m raw=>Some (value (decodePayload (trim raw)) m) end.
Definition inserted a:=match valueOf a with Some v=>[Object v]|None=>incoming a end.
Definition input xs:=flat_map incoming xs.
Definition output xs:=flat_map inserted xs.
Fixpoint cuts p xs: list Change :=
 match xs with
 | []=>[]
 | a::t=>let z:=p+length (incoming a) in
   let more:=cuts z t in
   match valueOf a with None=>more | Some v=>change p z v::more end end.
Lemma positive a:0<length (incoming a).
Proof. destruct a as [| |[] []];apply le_n_S,le_0_n. Qed.
Lemma progress p a:p<p+length (incoming a).
Proof.
 pose proof (plus_both (le_n p) (positive a)) as P.
 now rewrite <-plus_n_Sm,<-plus_n_O in P.
Qed.
Lemma permits x y z b : inside x y z b=true <-> x<=y /\ y<z /\ z<=b.
Proof. unfold inside. rewrite !andb_iff. unfold Nat.ltb,lt. rewrite <-!le_bool. intuition. Qed.
Theorem all_cuts xs:forall p from total,
 from<=p -> p+length (input xs)<=total -> admit from total (cuts p xs)=cuts p xs.
Proof.
 induction xs as [|a t IH];intros p from total L B;[reflexivity|].
 change (p+length (incoming a++input t)<=total) in B. rewrite length_app,assoc in B.
 cbn [cuts]. destruct (valueOf a) as [v|].
 - cbn [admit lo hi]. assert (G:inside from p (p+length (incoming a)) total=true).
   { apply permits. split;[exact L|]. split;[apply progress|exact (trans (plus_left _ _) B)]. }
   rewrite G. now rewrite IH by (try apply le_n;exact B).
 - apply IH;[exact (trans L (plus_left _ _))|exact B].
Qed.
Lemma exact_put (pre original rest:list Atom) v :
 put (pre++original++rest) (change (length pre) (length pre+length original) v)=
 pre++Object v::rest.
Proof.
 unfold put. cbn [lo hi tex]. induction pre;cbn [app length firstn skipn Nat.add].
 - induction original;cbn;auto.
 - now rewrite IHpre.
Qed.
Theorem reverse_install xs:forall pre post total,
 length (pre++input xs++post)<=total ->
 let '(edge,out):=install (pre++input xs++post) total (cuts (length pre) xs) in
 length pre<=edge /\ out=pre++output xs++post.
Proof.
 induction xs as [|a t IH];intros pre post total B.
 - split;[rewrite length_app in B;exact (trans (plus_left _ _) B)|reflexivity].
 - change (length (pre++(incoming a++input t)++post)<=total) in B.
   rewrite !app_assoc in B.
   specialize (IH (pre++incoming a) post total ltac:(rewrite !app_assoc;exact B)).
   change (input (a::t)) with (incoming a++input t).
   change (output (a::t)) with (inserted a++output t).
   rewrite <-app_assoc,(app_assoc pre (incoming a) (input t++post)).
   cbn [cuts]. rewrite length_app in IH.
   destruct (install (pre++incoming a++input t++post) total (cuts (length pre+length (incoming a)) t))
     as [edge out] eqn:I.
   rewrite (app_assoc pre (incoming a) (input t++post)) in I. rewrite I in IH.
   destruct IH as [K Q].
   unfold inserted. destruct (valueOf a) as [v|].
   + cbn [install]. rewrite I. cbn [lo hi]. rewrite (proj2 (permits _ _ _ _) (conj (le_0_n _) (conj (progress _ _) K))).
     split;[apply le_n|]. rewrite Q,<-app_assoc,exact_put. reflexivity.
   + rewrite I,Q. split;[exact (trans (plus_left _ _) K)|now rewrite !app_assoc].
Qed.

Lemma concat_map {A B} (f:A->list B) l r : flat_map f (l++r)=flat_map f l++flat_map f r.
Proof.
 induction l as [|x t IH];[reflexivity|]. cbn [app flat_map]. now rewrite IH,app_assoc.
Qed.
Definition markers a:=match a with Cell i=>[i]|_=>[] end.
Definition pictures a:=match a with Picture i=>[i]|_=>[] end.
Lemma text_barrier s : flat_map markers (map Glyph s)=[].
Proof. induction s;[reflexivity|apply IHs]. Qed.
Lemma picture_barrier s : flat_map pictures (map Glyph s)=[].
Proof. induction s;[reflexivity|apply IHs]. Qed.
Theorem cells_unchanged xs : flat_map markers (output xs)=flat_map markers (input xs).
Proof.
 induction xs as [|a t IH];[reflexivity|].
 change (flat_map markers (inserted a++output t)=flat_map markers (incoming a++input t)).
 rewrite !concat_map,IH. destruct a;[reflexivity|reflexivity|]. cbn [incoming].
 now rewrite text_barrier.
Qed.
Fixpoint photos xs:=match xs with
 | []=>[] | Keep (Picture id)::t=>id::photos t | _::t=>photos t end.
Theorem pictures_unchanged xs : flat_map pictures (output xs)=photos xs.
Proof.
 induction xs as [|[[]| |] t IH];try reflexivity;try exact IH.
 exact (f_equal (cons _) IH).
Qed.
Theorem detached before xs after :
 let raw:=before++input xs++after in
 let proposed:=cuts (length before) xs in
 let accepted:=admit 0 (length raw) proposed in
 accepted=proposed /\ snd (install raw (length raw) accepted)=before++output xs++after.
Proof.
 intros raw proposed accepted.
 assert (A:accepted=proposed).
 { apply all_cuts;[apply le_0_n|]. unfold raw. rewrite !length_app,assoc. apply plus_left. }
 rewrite A. split;[reflexivity|].
 pose proof (reverse_install xs before after (le_n (length raw))) as T.
 unfold raw,proposed in *. destruct (install _ _ _) as [i o]. exact (proj2 T).
Qed.
Print Assumptions grid_precedence.
Print Assumptions observe_and_write.
Print Assumptions detached.
Print Assumptions cells_unchanged.
Print Assumptions pictures_unchanged.
