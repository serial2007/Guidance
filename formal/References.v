(* Two different coordinates. A definition has source and parser rows,
   but consumes no client row after the deferred E projection. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor ScopeProgram ScopeNative InlineProgram InlineScope RepairKernel RecoveryProgram Recovery Notice Restriction ReferenceProgram.
Set Implicit Arguments.

(* Non-document callbacks prevent a hidden run, even if the block emits
   no glyphs. This excludes empty code and the horizontal rule. *)
Fixpoint docs n := match n with 0=>[] | S k=>Document::docs k end.

(* A materialized context has exactly the same ordered list of accepted
   runs as the source, including repeated names. The key denotes MD4C's
   normalized label observation. The reader can resolve multiple labels in
   one run, so lookup takes its entire ordered list of bindings. *)
Definition Binding := (nat * Text)%type.
Fixpoint firstKey (key:nat) (bindings:list Binding) :=
  match bindings with
  | []=>None
  | (id,value)::rest=>if Nat.eqb key id then Some value else firstKey key rest
  end.
Fixpoint full (names:Run->list Binding) runs :=
  match runs with
  | []=>[]
  | r::rs=>if accepted r then names r ++ full names rs else full names rs
  end.
Theorem context_exact (names:Run->list Binding) runs :
  bind runs=flat_map emitRun (catalog runs) /\
  full names runs=flat_map names (catalog runs).
Proof.
  induction runs as [|r rest [A B]];[now split|].
  cbn [bind full catalog]. destruct (accepted r);cbn [flat_map];now rewrite A,B.
Qed.

(* skip() is indexed by physical source positions, including the LF at
   each step. For the final line without LF the last position is virtual,
   and is never part of the returned half-open source range. *)
Definition wireLines ls := flat_map (fun s:Text=>s++[LF]) ls.

(* Table fields are independent paragraphs of a single parse. Their bits
   belong to n+1+2*i, never to the rows preceding the synthetic suffix. *)

(* The repair text is arbitrary. The right endpoint is held by the same
   command on both sides. Releasing it can hide a row, without transferring
   any source authority to the dependent rows. *)

(* Physical spelling survives isolation. Replacing the E glyphs by
   spaces in the declaration-only input keeps the next owner's address. *)

(* Qt can include a following E row or image in an IME notification.
   The endpoint is computed from the restricted change. Even when the
   notification extends past the next separator it cannot cross it. *)

(* Every row the reverse replacement loop actually visits, including an
   image cell whose displayed text is just U+FFFC, must take its opening
   bracket from the source slice. This links the scheduled rank to the
   very same ordered reference context as an ordinary fresh parse. *)
Require Import RefHistory RefProjectionProgram.

(* The rank used in the real call is a physical start and the read
   covers the entire interval, including internal line breaks. A broken
   leading line can coexist with a repaired later line in the same group. *)
