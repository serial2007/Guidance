(* State at the publication boundary. A missing live store represents a
   destroyed document, not revision zero. Text names exact UTF-16 units. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Native Pieces Reload Lifetime.
Record Store := storeAt { stamp:Ticket; image:NativeRoot }.
Definition Live := option Store.
Definition Result := (bool * Live)%type.
Definition refuse (current:Live) : Result := (false,current).
Definition replaceRoot ceiling t r : Result := (true,Some (storeAt (bump ceiling t) r)).
Definition whole text rich basis := rootState text text rich basis.
Definition coherent current :=
 match current with Some s=>soundRoot (image s) | None=>True end.
Definition unchanged issued (live:Live) :=
 match live with Some doc=>stamp doc=issued | None=>False end.
(* The writer has two independent representations until publication.
   The callback is an intermediate implementation argument, never a
   caller-supplied commit result. *)
Record Built := built { output:Text; tree:Text; changes:list Delta }.
Definition agrees b := tree b=output b.
Definition receipt (d:Delta) := match d with Some (_,p,_,k)=>(p,k) | None=>(0,0) end.
Record Transaction := draft {
  issued:Ticket; basis:NativeRoot; valid:bool; staged:bool;
  pending:Accumulator; privateTree:Text; applied:list Delta
}.
Definition consistency tx :=
 forall v, nativeCommit (content (basis tx)) (pending tx)=Some v ->
           privateTree tx=v.
Definition installable tx := valid tx=true /\ staged tx=true /\ consistency tx.

(* The two observations are separated by assembly. A later state may
   include a reentrant edit or expiry. Refusal preserves the state at the
   actual failing guard, not a snapshot from before another edit. *)
Record Readings := readings { atStart:Live; atSwap:Live }.
Definition Reconcile := Text -> Built -> Built.
Definition preservesTree (f:Reconcile) :=
 forall old b, agrees b -> agrees (f old b).
Definition touch (t:Ticket) (d:NativeRoot) := draft t d true false
 (Some (0,[])) (spelling d) [].
Definition sealed t d b := draft t d true true
 (Some (length (content d),output b)) (tree b) (changes b).
Definition failed t d := draft t d false true None [] [].
