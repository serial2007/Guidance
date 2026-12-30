(* All slices use the same pre-cut observations. The presence of a
   synthetic paragraph in a temporary QTextDocument is not an input.
   Qt provides the original frame, its neighbouring blocks and geometry. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Rendering RenderPolicy PlacementProgram.
Record TableOwner := ownerOf {
  separateParagraph:bool; bodyLeft:bool; blankLeft:bool; bodyRight:bool; blankRight:bool;
  inFlow:bool; authoredAlignment:bool
}.
Definition isolation t := classifyTable (separateParagraph t)
  (bodyLeft t) (blankLeft t) (bodyRight t) (blankRight t).
Definition eligible c t isolated :=
  alignTable (inFlow t) (centerDefault c) (markdownMode c) (authoredAlignment t) isolated.
Definition target c t :=
  andb (inFlow t)
    (andb (andb (centerDefault c) (orb (markdownMode c) (negb (authoredAlignment t))))
          (andb (orb (orb (separateParagraph t) (negb (bodyLeft t))) (blankLeft t))
                (orb (negb (bodyRight t)) (blankRight t)))).
Record Slice := cut { prior:bool; present:bool; matchingColumns:bool }.
Definition resolveSlice c t s :=
  let fresh:=isolation t in
  let reuse:=reuseProjection (matchingColumns s) (present s) (prior s) fresh in
  eligible c t (if reuse then prior s else fresh).
Theorem stale_rejected epoch present old fresh :
 reuseProjection epoch present old fresh=true <->
 epoch=true /\ present=true /\ old=fresh.
Proof. destruct epoch,present,old,fresh;cbn;intuition discriminate. Qed.
Theorem slice_exact c t s : resolveSlice c t s=target c t.
Proof.
 unfold resolveSlice.
 destruct (reuseProjection _ _ _ _) eqn:E;[apply stale_rejected in E;rewrite (proj2 (proj2 E))|];
 unfold eligible,target,alignTable,tableCenter,center,isolation,classifyTable,standaloneTable;
 destruct (inFlow t),(centerDefault c),(markdownMode c),(authoredAlignment t);reflexivity.
Qed.
(* Horizontal origin is computed from the same fitted tracks for all
   residents, including a mixture of cache hits and new projections. *)
Definition origin c t s (viewport width fallback:nat) :=
 if resolveSlice c t s then Nat.div2 (viewport-width) else fallback.
Theorem one_origin c t first second viewport width fallback :
 origin c t first viewport width fallback=origin c t second viewport width fallback.
Proof. unfold origin. now rewrite !slice_exact. Qed.
Theorem every_band c t slices viewport width fallback :
 map (fun s=>origin c t s viewport width fallback) slices=
 map (fun _=>if target c t then Nat.div2 (viewport-width) else fallback) slices.
Proof. induction slices;[reflexivity|]. cbn [map]. rewrite IHslices. unfold origin at 1. now rewrite slice_exact. Qed.
Print Assumptions stale_rejected.
Print Assumptions every_band.

(* A structural title and a blank trailing edge have the same placement
   whether or not a previous import recorded a paragraph boundary. *)
Theorem structural_neighbour c s flag ink body :
 centerDefault c=true ->
 resolveSlice c (ownerOf flag false ink body true true false) s=true.
Proof.
 intro H. rewrite slice_exact. unfold target. cbn [inFlow authoredAlignment separateParagraph
   bodyLeft blankLeft bodyRight blankRight]. rewrite H. now destruct flag,body,(markdownMode c).
Qed.
Theorem inline_neighbour c s :
 resolveSlice c (ownerOf false true false true true true false) s=false.
Proof. rewrite slice_exact. unfold target. destruct (centerDefault c),(markdownMode c);reflexivity. Qed.
Print Assumptions structural_neighbour.
