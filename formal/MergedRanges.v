(* OriginRuns as a pointwise sequence. Retention is a property of an
   original occurrence, not equality of its displayed value. Use any A,
   e.g. a UTF-16 unit paired with its immutable buffer and offset. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations NativeEdit Rank Balance StringEditor
 Restriction RefHistoryProgram RefHistory SeriesProgram.
Set Implicit Arguments.
Section Cuts.
Variable A:Type.
Fixpoint denotes (xs:list (option A)) (doc:list A) :=
 match xs,doc with
 | [],[]=>True
 | Some a::tail,b::rest=>a=b /\ denotes tail rest
 | None::tail,_::rest=>denotes tail rest
 | _,_=>False end.

Lemma skip_sum {B:Type} n m (xs:list B) : skipn (n+m) xs=skipn m (skipn n xs).
Proof.
 revert xs. induction n;intros xs;[reflexivity|].
 destruct xs;[destruct m;reflexivity|apply IHn].
Qed.

Inductive edits : list A -> option (list (option A)) -> list A -> option (list (option A)) -> Prop :=
 | start : forall d k, edits d k d k
 | change : forall d k l x r y marks, edits d k (l++x++r) marks ->
   edits d k (l++y++r)
    (recordCut marks (length l) (length x) (length y) (length (l++y++r))).

End Cuts.

(* The input here is the ordered run map, with arbitrary edits on each
   side of each survivor. The source of every gap is the target document. *)
Inductive Chain :=
 | Last (old new:Text)
 | Next (old new same:Text) (more:Chain).
Fixpoint units side q : Text :=
 match q with
 | Last a b=>if (side:bool) then b else a
 | Next a b c rest=>(if side then b else a)++c++units side rest end.
Fixpoint runs x y q :=
 match q with
 | Last _ _=>[]
 | Next a b c rest=>let i:=x+length a in let j:=y+length b in
   survivor i j (length c)::runs (i+length c) (j+length c) rest end.
