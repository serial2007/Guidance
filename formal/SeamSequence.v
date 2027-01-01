(* The last published source is derived from the entire operation
   trace. The independent reader gets neither the previous frame nor
   earlier token decisions. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender StringEditor Rendering LiveEdit EditSpecification
 FencedCommand RenderModel LocalRows EditClosure SeamReparse.
Theorem after_operations read s events cuts c limit :
 let live:=performAll limit (openFile c s) events in
 let disk:=readString (pieces cuts (units (source (store live)))) in
 let '(_,wanted):=requireAll limit c (beginDocument s) events in
 let raw:=units (source (store live)) in
 raw=units (source wanted) /\ Reparsed read raw /\
 markdown read raw=markdown read (units disk) /\
 tape read raw=tape read (units disk) /\
 forall i n,measured read raw i n=measured read (units disk) i n.
Proof.
 pose proof (local_equals_reopened s events cuts c limit) as E.
 cbn zeta in E |- *. destruct (requireAll _ _ _ _) as [cfg wanted].
 destruct E as [A [_ [B _]]]. rewrite B,A.
 split;[reflexivity|]. split;[apply rebuilt|]. now repeat split.
Qed.
Print Assumptions after_operations.
