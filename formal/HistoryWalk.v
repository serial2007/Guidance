(* Multiple undos, then redos, starting anywhere in a directed history.
   The compact machine must recover the original image even when the
   reverse stack discards its older, unrelated suffix at every push. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender NativeEdit Operations Rendering StringEditor Rank Balance Restriction FragmentState HistorySelection RefHistoryProgram RefHistory SeriesProgram SeriesProjection SparseReplay DirectedHistory.
Require TraceHistory PageSplice.
Definition step cap:=play cap (@permissive Paragraph).

Fixpoint walk {A:Type} (f:A->A) n s:=
 match n with 0=>s | S k=>walk f k (f s) end.

Fixpoint focus n (v:Image) (xs:list Image) :=
 match n,xs with
 | S k,h::t=>focus k h t
 | _,_=>v end.

Lemma depth d real spec:Trail d real spec ->length real=length spec.
Proof. intro T. induction T;cbn [length];congruence. Qed.
Definition orient {A} undo (s:Stacks A):=if undo:bool then s else swap s.
Definition cycle undo cap revCap n s :=
 let first:=orient undo s in
 let turn:=walk (step cap) n first in
 current (walk (step revCap) n (swap turn)).
