(* The HTML comparison uses the actual candidate document recovered
   from a single source. Bind the selected rows to the admitted version.
   A table at the start of a detached fragment needs one opening root,
   already supplied by the prefix in the destination document. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Selection Restriction Damage ScopeBoundaries OwnerSurface.
Require StructuralProgram StructuralRoute WebMaterial AuthorityTrace ClipboardOrigin CapturedRows ClipboardPolicyProgram ClipboardPolicy
 ClipboardTransferProgram OwnerRows RowIntervals OwnerSequence InlineOwners SemanticProgram
 FragmentState SourceMarkup.

Definition Sites:=nat->ClipboardTransferProgram.Field.
Fixpoint decorate (homes:Sites) i (xs:list SemanticProgram.ObservedRow) :=
 match xs with
 | []=>[]
 | h::t=>ClipboardPolicyProgram.row (homes i) h::decorate homes (S i) t end.
Lemma erase homes xs:forall i,map ClipboardPolicyProgram.content (decorate homes i xs)=xs.
Proof. induction xs;intro i;[reflexivity|]. cbn [decorate map ClipboardPolicyProgram.content]. now rewrite IHxs. Qed.
Definition measured p sites d:=decorate sites 0 (CapturedRows.capture
 (AuthorityTrace.attributes d) true p (AuthorityTrace.rows d)).
Definition stream d:=map (ClipboardOrigin.packetRow (AuthorityTrace.attributes d)) (AuthorityTrace.rows d).
Definition comparable p left right a b:=
 ClipboardPolicyProgram.sameContent (measured p left a) (measured p right b)=true /\
 StructuralProgram.sameGrids false (AuthorityTrace.tables a) (AuthorityTrace.tables b)=true.
Lemma alternatives p left right a b:comparable p left right a b ->
 map ClipboardPolicyProgram.home (measured p left a)=map ClipboardPolicyProgram.home (measured p right b) /\
 stream a=stream b.
Proof.
 intros [A _]. destruct (ClipboardPolicy.typed_offer p _ _ _ _ _ _ A (erase _ _ _) (erase _ _ _)) as [D [_ E]].
 exact (conj D E).
Qed.
Lemma frame_identity p left right a b:comparable p left right a b ->
 map (StructuralRoute.visibleGrid false) (AuthorityTrace.tables a)=
 map (StructuralRoute.visibleGrid false) (AuthorityTrace.tables b).
Proof. intros [_ H]. now apply StructuralRoute.grid_keys. Qed.
Definition projected t xs:=map (packet t) (layout t (InlineOwners.content xs)).
Lemma read_packet refs t xs:
 stream (reader refs t true (InlineOwners.wire xs))=projected (t true) xs.
Proof.
 unfold reader. rewrite InlineOwners.any_sequence. apply (numbered (t true) _ []).
Qed.
Lemma concat left right:InlineOwners.content (left++right)=
 InlineOwners.content left++InlineOwners.content right.
Proof. unfold InlineOwners.content. now rewrite !RowIntervals.map_join. Qed.
Definition start t left middle:=
 length (map (packet t) (opening (InlineOwners.content (left++middle))))+
 length (OwnerRows.address t (InlineOwners.content left)).
Definition cropped t xs (rs:list OwnerRows.Presented):=
 firstn (length (OwnerRows.address t (InlineOwners.content xs)))
    (skipn (length (opening (InlineOwners.content xs))) rs).
Definition region t left middle (actual:list OwnerRows.Presented):=
 firstn (length (OwnerRows.address t (InlineOwners.content middle)))
   (skipn (start t left middle) actual).
Lemma omit_root t xs:
 cropped t xs (projected t xs)=OwnerRows.address t (InlineOwners.content xs).
Proof.
 unfold cropped,projected,layout. rewrite RowIntervals.map_join.
 rewrite <- (RowIntervals.map_length (packet t) (opening (InlineOwners.content xs))).
 rewrite OwnerRows.skip,RowIntervals.map_join. apply RowIntervals.keep_rows.
Qed.
Lemma through_join t left middle right:middle<>[] ->
 region t left middle (projected t (left++middle++right))=
 OwnerRows.address t (InlineOwners.content middle).
Proof.
 intro M.
 assert (K:opening (InlineOwners.content (left++middle++right))=
           opening (InlineOwners.content (left++middle))).
 { destruct left as [|l ls];[destruct middle as [|m ms];[contradiction|destruct m]|destruct l];reflexivity. }
 unfold region,projected,start,layout,OwnerRows.address.
 rewrite K,RowIntervals.map_join.
 rewrite !concat,!flat_join,!RowIntervals.map_join.
 rewrite <-!app_assoc,<-length_app,app_assoc. rewrite OwnerRows.skip. apply RowIntervals.keep_rows.
Qed.

(* The stored code and the incoming HTML are joined through the very
   same fragment. Neither range length nor field count is an input. *)
Definition installed refs t left middle actual:=
 region t left middle actual=OwnerRows.address t (InlineOwners.content middle) /\
 WebMaterial.preserved (region t left middle actual) /\
 forall p sites other html,
 let candidate:=reader refs (fun _=>t) true (InlineOwners.wire middle) in
 comparable p sites other html candidate ->
 map (StructuralRoute.visibleGrid false) (AuthorityTrace.tables html)=
 map (StructuralRoute.visibleGrid false) (AuthorityTrace.tables candidate) /\
 map ClipboardPolicyProgram.home (measured p sites html)=
 map ClipboardPolicyProgram.home (measured p other candidate) /\
 cropped t middle (stream html)=region t left middle actual /\
 WebMaterial.preserved (stream html) /\
 WebMaterial.applied (cropped t middle (stream html))=WebMaterial.applied (region t left middle actual).
Theorem through_version refs t left middle right actual :
 middle<>[] ->actual=projected t (left++middle++right) ->
 installed refs t left middle actual.
Proof.
 intros M E. split;[rewrite E;now apply through_join|].
 split;[apply WebMaterial.intact|]. intros p sites other html candidate A.
 split;[exact (frame_identity _ _ _ _ _ A)|].
 destruct (alternatives _ _ _ _ _ A) as [D S]. split;[exact D|].
 assert (G:cropped t middle (stream html)=region t left middle actual).
 { rewrite S,E. unfold candidate. rewrite read_packet,omit_root. symmetry. now apply through_join. }
 split;[exact G|]. split;[apply WebMaterial.intact|now rewrite G].
Qed.
Print Assumptions through_version.
