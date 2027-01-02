(* Bridge the changed source to the document grammar. A later delimiter
   may acquire a new mate outside the edited owner. Only raw units are
   preserved there. All syntax claims refer to the NEW spelling. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Rendering StringEditor NativeEdit Kernel Operations
  Selection Rank Balance SourceRows RowIntervals SourceLex SourceMarkup SourceBlocks
  SourceDisplay SourceLayers RenderModel MarkdownGrammar EditClosure
  LocationLoop DelimiterCuts DelimiterTrace OwnerKernel OwnerPath OwnerReplay
  QtOwnership ReceiptCut.
Set Implicit Arguments.

Definition freshlyPaired previous cfg old next :=
 let live:=refresh cfg (physical (units next)) (freshView previous old) in
 let tree:=recognize next in
 Derives next tree /\ (forall t,Derives next t->t=tree) /\
 structural (shown live)=classifiedSource next /\
 sections (shown live)=fragments tree /\ decisions (shown live)=votes tree /\
 shown live=reopen cfg next /\
 (forall body, let refs:=dictionary (sourceRows tree) in
   Lexes refs None body (tokens refs body) /\
   (forall ts, Lexes refs None body ts -> ts=tokens refs body) /\
   (forall keep pre t post outer,
     tokens refs body=pre++t::post -> keep t=true ->
     let prefix:=outer++flat_map slice pre in
     complete (lookup (length prefix) (index keep (length outer) (tokens refs body)))
       (outer++body) prefix (slice t) (flat_map slice post))).

Theorem reparse_document previous cfg old next : freshlyPaired previous cfg old next.
Proof.
  unfold freshlyPaired. rewrite refresh_exact.
  pose proof (grammar_frame cfg next) as H. rewrite initial_exact in H.
  destruct H as [A [B [C _]]]. split;[apply derivation|].
  split;[intros;now symmetry;apply unique_tree|].
  split;[exact A|]. split;[exact B|]. split;[exact C|].
  split;[reflexivity|]. intro body. destruct (lexical_cover (dictionary (sourceRows (recognize next))) body) as [L _].
  split;[exact L|]. split.
  - intros ts D. exact (lexical_unique _ _ _ _ D _ L).
  - intros. now apply index_correct.
Qed.

(* A single accepted raw cut. The count uses both ends of the selected
   spellings, including the closing unit of the final object. *)
Definition rewritten old (c:Cut) payload :=
  spliceString old (beginAt c) (past c-beginAt c) payload.

(* Apply every patch in an owner before recomputing its boundaries.
   The appended rest is outside this batch. No delimiter locations,
   parsed tokens or correct damage interval enter the computation. *)

(* Repeat with the output of the preceding version. The document
   grammar sees the resulting source at every intermediate step. *)
Record Batch := batch { config:Config; from_:nat; stop:nat; patches:list Patch }.
Fixpoint advanceBatches old (previous:Config) jobs :=
  match jobs with
  | []=>old
  | b::rest=>
      let next:=match merge (from_ b) (stop b) (from_ b) (units old) (patches b) with
      | Some (wire,[])=>spliceString old (from_ b) (stop b-from_ b) (asString wire)
      | _=>old end in
      advanceBatches next (config b) rest
  end.
Fixpoint repaintBatches old view jobs :=
  match jobs with
  | []=>view
  | b::rest=>
      let next:=advanceBatches old (config b) [b] in
      repaintBatches next (refresh (config b) (physical (units next)) view) rest
  end.
Fixpoint finalConfig initial jobs :=
  match jobs with []=>initial | b::rest=>finalConfig (config b) rest end.
