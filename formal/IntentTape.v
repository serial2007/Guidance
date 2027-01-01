(* A position owns more than its character. Attach its stable paragraph
   role, code language and table address to each surviving position. A
   header separately records the neighbouring joins. Removing one header
   cannot silently change the owner or face on any surviving character. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Native NativeEdit Rendering StringEditor
 Rank Balance Selection Restriction Damage ScopeBoundaries Kernel SemanticProgram.
Require SemanticProjection StructuralRoute OwnerReplay RowIntervals.
Definition Signature:=(Text*Structure*list (option Text))%type.
Inductive Unit:=
 | Start (role:Structure)
 | Glyph (class:Structure) (ch:nat) (appearance:option Text).
(* Joins belong to the separator. The actual list marker, cell, code
   owner kind and all independent paragraph properties remain. *)
Definition stable s:=
 structure (literal s) (code s) (rule s) false false (heading s) (task s) (hard s)
    (quote s) (indentation s) (language s) (paragraph s) (cell s) (listing s).
Fixpoint glyphs owner (text:Text) (styles:list (option Text)):list Unit:=
 match text with
 | []=>[]
 | c::t=>match styles with
    | []=>Glyph owner c None::glyphs owner t []
    | f::rest=>Glyph owner c f::glyphs owner t rest end end.
Definition line (s:Signature):=let '(body,r,styles):=s in
 Start r::glyphs (stable r) body styles.
Record Sheet:=sheet { tape:list Unit; frames:list (Text*Text) }.
Definition image mode d:=
 sheet (flat_map (fun row=>line (SemanticProjection.signature row)) (SemanticProjection.contents d))
       (map (StructuralRoute.visibleGrid mode) (SemanticProjection.frames d)).
Lemma expand xs:flat_map (fun row=>line (SemanticProjection.signature row)) xs=
 flat_map line (map SemanticProjection.signature xs).
Proof. induction xs;[reflexivity|]. cbn [flat_map map]. now rewrite IHxs. Qed.
Theorem shared p mode a b:
 SemanticProjection.appearance p mode a=SemanticProjection.appearance p mode b ->
 image mode a=image mode b.
Proof.
 intro E. unfold SemanticProjection.appearance in E. injection E as _ T G.
 unfold image. now rewrite !expand,T,G.
Qed.
Lemma glyph_count r s:forall v,length (glyphs r s v)=length s.
Proof.
 induction s;intro v;[reflexivity|]. destruct v;cbn [glyphs length];now rewrite IHs.
Qed.
Theorem size_matches d mode:
 length (tape (image mode d))=length (QtSliceProgram.wire (SemanticProjection.unitsOf d)).
Proof.
 unfold image,SemanticProjection.unitsOf. cbn [tape]. induction (SemanticProjection.contents d) as [|r t IH];[reflexivity|].
 cbn [flat_map map QtSliceProgram.wire]. rewrite !length_app,IH.
 unfold line,SemanticProjection.signature. cbn [length]. now rewrite glyph_count,<-plus_n_Sm.
Qed.

(* Relative coordinates are interpreted after each of the preceding
   declared edits. Declarations do not receive the post-state. *)
Inductive Op:=
 | Erase (anchor focus:nat)
 | Insert (anchor focus:nat) (units:list Unit)
 | Reclassify (position count:nat) (newClass:Structure)
 | SetFrame (slot count:nat) (values:list (Text*Text)).
Definition classify r x:=match x with
 | Start _=>Start r | Glyph _ c f=>Glyph (stable r) c f end.
Definition applyRange {A:Type} (xs:list A) i n (v:list A):=
 if permits 0 (length xs) i n then Some (firstn i xs++v++skipn (i+n) xs) else None.
Definition replace s a b v:=
 let i:=lowerEdge a b in let j:=upperEdge a b in
 option_map (fun t=>sheet t (frames s)) (applyRange (tape s) (S i) (j-i) v).
Definition applyOp s op:=
 match op with
 | Erase a b=>replace s a b []
 | Insert a b v=>replace s a b v
 | Reclassify i n r=>
   let payload:=map (classify r) (firstn n (skipn i (tape s))) in
   option_map (fun t=>sheet t (frames s)) (applyRange (tape s) i n payload)
 | SetFrame i n v=>option_map (sheet (tape s)) (applyRange (frames s) i n v)
 end.
Fixpoint run s ops:=match ops with
 | []=>Some s | op::t=>match applyOp s op with None=>None|Some u=>run u t end end.
Definition equality (a b:Sheet):{a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Definition agrees expected actual:=
 match expected with None=>false|Some goal=>if equality goal actual then true else false end.
Theorem exact expected actual:agrees expected actual=true <->expected=Some actual.
Proof.
 destruct expected as [e|];[unfold agrees;destruct (equality e actual);intuition congruence|split;discriminate].
Qed.
Lemma suffix0 {A:Type} (l sub r:list A):
 firstn (length l) (l++sub++r)=l /\
 skipn (length l+length sub) (l++sub++r)=r.
Proof.
 split;[apply RowIntervals.keep_rows|]. rewrite <-length_app,app_assoc. apply RowIntervals.keep_rows.
Qed.

Theorem splice_authority root prefix removed suffix grids new (backward:bool):
 let i:=length prefix in let z:=i+length removed in
 let a:=if backward then z else i in let b:=if backward then i else z in
 let old:=sheet (root::prefix++removed++suffix) grids in
 replace old a b new=Some (sheet (root::prefix++new++suffix) grids).
Proof.
 intros i z a b old. unfold replace,a,b. destruct (StringEditor.edges i z backward
    (proj1 (le_bool _ _) (plus_left i (length removed)))) as [L R].
 rewrite L,R. unfold z. rewrite sub_plus.
 change (option_map (fun t=>sheet t grids)
    (applyRange ((root::prefix)++removed++suffix) (length (root::prefix)) (length removed) new)=
     Some (sheet ((root::prefix)++new++suffix) grids)).
 unfold applyRange.
 assert (A:Nat.leb (length (root::prefix)+length removed)
    (length ((root::prefix)++removed++suffix))=true).
 { apply le_bool. rewrite !length_app,assoc. apply plus_left. }
 assert (B:Nat.leb (length (root::prefix)) (length ((root::prefix)++removed++suffix))=true)
   by (apply le_bool;rewrite length_app;apply plus_left).
 unfold permits. rewrite B,(suffix_fits _ _ _ A).
 destruct (suffix0 (root::prefix) removed suffix) as [P Q]. rewrite P,Q. reflexivity.
Qed.
Definition remove_at len backward :=
 Erase (if backward:bool then len+1 else len) (if backward then len else len+1).
Theorem boundary_only root prefix r suffix grids backward actual :
 let old:=sheet (root::prefix++Start r::suffix) grids in
 agrees (run old [remove_at (length prefix) backward]) actual=true <->
 actual=sheet (root::prefix++suffix) grids.
Proof.
 intro old. apply iff_trans with
   (run old [remove_at (length prefix) backward]=Some actual);[apply exact|].
 pose proof (splice_authority root prefix [Start r] suffix grids [] backward) as H.
 change (applyOp old (remove_at (length prefix) backward)=Some (sheet (root::prefix++suffix) grids)) in H.
 cbn [run]. rewrite H. intuition congruence.
Qed.
Theorem no_escape root prefix r before prior after face c grids backward actual :
 let old:=sheet (root::prefix++Start r::before++Glyph (stable prior) c face::after) grids in
 agrees (run old [remove_at (length prefix) backward]) actual=true ->
 skipn (S (length prefix+length before)) (tape actual)=Glyph (stable prior) c face::after.
Proof.
 intros old K. apply boundary_only in K. rewrite K. cbn [tape skipn].
 rewrite <-length_app,app_assoc. apply RowIntervals.keep_rows.
Qed.
Theorem changed_owner root prefix r before prior after face c grids backward actual next rest :
 code prior<>code next ->
 let old:=sheet (root::prefix++Start r::before++Glyph (stable prior) c face::after) grids in
 skipn (S (length prefix+length before)) (tape actual)=Glyph (stable next) c face::rest ->
 agrees (run old [remove_at (length prefix) backward]) actual=false.
Proof.
 intros N old Q. destruct (agrees _ _) eqn:E;[|reflexivity].
 pose proof (no_escape root prefix r before prior after face c grids backward actual E) as G.
 rewrite Q in G. pose proof (f_equal (fun xs=>match xs with Glyph s _ _::_=>code s|_=>false end) G) as K. exfalso. apply N. exact (eq_sym K).
Qed.
Print Assumptions changed_owner.
Print Assumptions shared.
