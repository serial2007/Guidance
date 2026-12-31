(* A single ordered choice at a cursor not already owned by a block.
   This is the contract against which the C++ enum dispatch is checked.
   No pair of independent recognizers can both consume the same prefix. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Rendering Balance StringEditor MarkdownGrammar SourceLex SourceMarkup SourceBlocks
  SourceLayers SourceWindow SourceDisplay SourceReport RawSource InlineProgram
  MathKernel MathProgram ContainerProgram ContainerRepairProgram ScopeProgram
  ScopeNative Scopes ScopeBoundaries StableRejoin PasteProgram.

(* A malformed cell and a complete code owner are classified independently
   of errors at any other rank, even if a distant delimiter points into it. *)
Theorem owned_occurrences (s:string) :
 let parsed:=documentParts (fromString s) in
 let units_:=map partUnit parsed in
 published (parseUnits units_)=map (fun u=>(u,localVote u)) (barriers units_).
Proof. intros;apply all_barriers. Qed.
Theorem one_cell refs head col align i s :
 let cell:=ownedField refs head col align i s in
 grid (partUnit cell)=true /\
 (cellOpaque s=true -> localVote (partUnit cell)=false).
Proof.
 cbn zeta. unfold ownedField,cellOpaque.
 destruct (codeCell s) as [[a b]|];[now split|split;[reflexivity|discriminate]].
Qed.
Theorem code_is_an_island refs h text :
 let p:=independent refs (entry h (Fenced Code) text) in
 map partUnit p=[unitOf (wire h) true false false false 0] /\
 flat_map displayed p=[inkOf 0 [] (CodeRun text)].
Proof. now split. Qed.
Theorem recovery_keeps_cardinality before after :
 length (renew (parseUnits before) after)=length after.
Proof. rewrite renew_exact. apply (count_run 0). Qed.

(* What the external comparison is actually observing. The executable
   computes the incremental row classifier, not a stored test transcript. *)
Definition observeFrame frame_ :=
 let entries:=resolved (sections frame_) (masks (decisions frame_)) in
 summary entries::diagnostics entries [].
Theorem native_probe_connection s c :
 signature (units s)=observeFrame (reopen c s).
Proof.
 unfold signature,observeFrame,reopen,fromString. rewrite raw_roles.
 cbn [sections decisions]. unfold parseUnits. now rewrite joined_damage.
Qed.
(* A client choosing the single raster representation cannot take away
   the independent file offer. A plain-text-only command bypasses both. *)
Theorem picture_delivery count prose :
 (multiImagePreview count=true <-> 1<count) /\
 (offerFiles count prose=true <-> 1<count \/ (count=1 /\ prose=true)).
Proof.
 assert (L:multiImagePreview count=true <-> 1<count).
 { unfold multiImagePreview,Nat.ltb. split;[apply (proj2 (le_bool _ _))|apply (proj1 (le_bool _ _))]. }
 split;[exact L|]. unfold offerFiles.
 assert (B: Nat.eqb count 1=true <-> count=1).
 { split;[apply eqb_true|intros ->;reflexivity]. }
 destruct (multiImagePreview count),(Nat.eqb count 1),prose;cbn in *;intuition discriminate.
Qed.
Print Assumptions winning_prefix.
Print Assumptions code_is_an_island.
Print Assumptions native_probe_connection.
Print Assumptions picture_delivery.

(* The caller does not have to supply a successful prefix decomposition.
   Recover one from the ordered dispatch, including its catch-all. *)
Definition earliest (c next:nat) (winner:Lead) :=
 exists before after,priority=before++winner::after /\
   any (fun h=>admits h c next) before=false /\ admits winner c next=true.
Lemma choose_witness xs c next :
 let order:=xs++[PlainUnit] in
 exists before after,order=before++choose order c next::after /\
   any (fun h=>admits h c next) before=false /\ admits (choose order c next) c next=true.
Proof.
 induction xs as [|x xs IH];cbn zeta.
 - exists [],[]. repeat split.
 - cbn [app choose]. destruct (admits x c next) eqn:A.
   + exists [],(xs++[PlainUnit]). repeat split;assumption.
   + destruct IH as [l [r [E [F G]]]]. exists (x::l),r.
     split;[cbn [app];f_equal;exact E|]. cbn [any]. now rewrite A,F.
Qed.
Theorem actual_priority c tail : earliest c (peek tail) (lexicalStart c tail).
Proof.
 unfold lexicalStart. rewrite first_applicable.
 exact (choose_witness (LineStart::HtmlStart::CodeStart::ImageStart::LabelStart::
          DestinationStart::MathStart::EscapeStart::EmphasisStart::FieldEdge::[]) c (peek tail)).
Qed.
Print Assumptions actual_priority.
