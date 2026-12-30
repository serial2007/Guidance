(* An arity conflict is a single literal owner across all columns.
   Its marker, the visible glyphs, and its physical column coverage are
   different observations. Preserve all three across history snapshots. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations ScopeProgram ScopeNative Scopes ScopeBoundaries
  Rendering SourceMarkup SourceBlocks SourceLayers SourceDisplay SourceReport MarkdownGrammar.

Record Region := region { extraRows:nat; extraColumns:nat; spelling_:Text }.
Definition copyRegion r :=
 let m:=S (extraRows r) in let n:=S (extraColumns r) in
 if spanning m n then region (m-1) (n-1) (spelling_ r)
 else region 0 0 (spelling_ r).
Lemma span_preserved r : copyRegion r=r.
Proof.
 destruct r as [[|a] [|b] s]; reflexivity.
Qed.
Theorem history_grid rows : map copyRegion rows=rows.
Proof. induction rows;[reflexivity|]. cbn [map]. now rewrite span_preserved,IHrows. Qed.

(* A bounded old row is replaced by one or several independent cells.
   Error classification outside that row must not change, even if the
   number of display units changes. This includes the inverse operation. *)
Theorem literal_to_cells prefix suffix row cells :
 row<>[] -> barriersOnly cells -> cells<>[] ->
 let old:=unitOf row false true true false 0 in
 let base:=length prefix in
 let after:=moveRows (base+1) (base+length cells) suffix in
 let l:=masks (parseUnits prefix) in let r:=masks (run (base+1) suffix) in
 masks (parseUnits (prefix++old::suffix))=l++true::r /\
 masks (parseUnits (prefix++cells++after))=l++map localVote cells++r.
Proof.
 intros N C B old base after l r.
 assert (H:barriersOnly [old]) by (constructor;[reflexivity|constructor]).
 pose proof (@replace_strip prefix [old] cells suffix H ltac:(discriminate) C B) as T.
 assert (V:localVote old=true) by (apply table_vote; auto).
 cbn [map length app] in T. now rewrite V in T.
Qed.

Theorem literal_row_observation p a rest :
 wire p<>[] ->
 let owner:=Outer (TableFault a) (prefix p) (ancestors p) in
 let damaged:=part owner (wire p) [] false true true false 0 in
 localVote (partUnit damaged)=true /\
 visibleInk damaged true=[inkOf 0 [] (TextRun (wire p))] /\
 gridSlots ((owner,visibleInk damaged true,row (wire p) ErrorRow)::rest)=
 length a+gridSlots rest.
Proof.
 intros H owner damaged. split;[apply table_vote;auto|now split].
Qed.
Print Assumptions history_grid.
Print Assumptions literal_to_cells.
Print Assumptions literal_row_observation.

(* The premise describes an arity conflict independently of the C++
   gate. Replacing the gate by a constant must make this proof fail. *)
Require Import SourceLex Balance NativeEdit.
Theorem arity_conflict p a tail :
 a<>[] -> ordinary p=true -> continuesGrid p=true ->
 let s:=trim (payload p) in let fs:=columnsOf (length a) (payload p) in
 (headIs (Nat.eqb 124) s=true \/ 1<length fs) ->
 length fs<>length a ->
 (trailingEmpty s=true -> length fs<>length a-1) ->
 SourceBlocks.blocks a (p::tail)=entry p (TableFault a) []::SourceBlocks.blocks a tail.
Proof.
 intros NE O C s fs candidate wrong short.
 assert (A:isEmpty a=false) by (destruct a;[contradiction|reflexivity]).
 assert (F:fieldCount (length a) (length fs) (trailingEmpty s)=false).
 { unfold fieldCount.
   destruct (Nat.eqb (length a) (length fs)) eqn:D.
   - apply eqb_true in D. symmetry in D. contradiction.
   - destruct (trailingEmpty s) eqn:T.
     + specialize (short eq_refl).
       destruct (Nat.eqb (length fs) (length a-1)) eqn:Q.
       * apply eqb_true in Q. contradiction.
       * now destruct (Nat.leb 1 (length a)),(Nat.ltb 0 (length fs)).
     + now destruct (Nat.ltb 0 (length fs)). }
 assert (R:repairRow (length fs) (headIs (Nat.eqb 124) s)=true).
 { unfold repairRow. destruct candidate as [H|H].
   - now rewrite H.
   - unfold Nat.ltb. rewrite (proj1 (le_bool _ _) H).
     now destruct (headIs _ _). }
 exact (proj1 (@row_isolation a p tail A O C F R)).
Qed.

Theorem matching_arity p a tail :
 a<>[] -> ordinary p=true -> continuesGrid p=true ->
 let fs:=columnsOf (length a) (payload p) in
 length fs=length a ->
 SourceBlocks.blocks a (p::tail)=entry p (TableRow false a fs) []::SourceBlocks.blocks a tail.
Proof.
 intros NE O C fs size.
 assert (A:isEmpty a=false) by (destruct a;[contradiction|reflexivity]).
 cbn [SourceBlocks.blocks]. rewrite A. unfold dataFields. rewrite O,C.
 cbn [andb]. fold fs. rewrite size. unfold fieldCount.
 rewrite self_equal. destruct a;[contradiction|reflexivity].
Qed.
Print Assumptions arity_conflict.
Print Assumptions matching_arity.
