(* Byte-accurate link between MD4C delivery and the scoped punctuation
   machine. The capture contains no caller-supplied bracket decisions. *)
From Corelib Require Import Lists.ListDef Init.Nat.
Require Import EditRender Operations StringEditor Rank Balance MathProgram ScopeBoundaries InlineProgram InlineScope SourceLex SourceMarkup CallbackProgram EscapeKernel EscapeProgram EscapeOwnership.
Require NativeEntities ImageTarget ParserBytesProgram.

Fixpoint leadingSlashes s:=
 match s with []=>0 | c::t=>if Nat.eqb c 92 then S (leadingSlashes t) else 0 end.
Definition escaped prefix :=
 Nat.odd (leadingSlashes (reverseText prefix)).
Definition quoted prefix c count :=
 andb (andb (Nat.eqb count 1) (negb (Nat.eqb c 92))) (escaped prefix).

Definition entityUnit bytes :=
 match entityName (firstn (length bytes-2) (skipn 1 bytes)) with
 | [c]=>if Nat.leb c 255 then c else 0
 | _=>0 end.
Definition guardedEntity bytes p end_ count :=
 andb (andb (Nat.leb count (end_-p)) (Nat.ltb 2 count))
  (andb (Nat.eqb (peek bytes) 38)
        (Nat.eqb (peek (skipn (count-1) bytes)) 59)).
Definition normal r bytes :=
 let a:=rowBegin r in let i:=CallbackProgram.offset r in
 let k:=CallbackProgram.count r in
 let prefix:=selected bytes a (i-a) in let c:=peek (skipn i bytes) in
 if quoted prefix c k then [Unit a c false true] else
 map (fun x=>Unit a x true false) (selected bytes i (Nat.min k (rowEnd r-i))).
Definition payload kind r bytes :=
 let a:=rowBegin r in let i:=CallbackProgram.offset r in let k:=CallbackProgram.count r in
 let token:=selected bytes i k in
 match kind with
 | NormalText=>normal r bytes
 | EntityText=>if guardedEntity token i (rowEnd r) k
     then [Unit a (entityUnit token) false false] else []
 | _=>[]
 end.
Definition dispatch bytes e :=
 match e with
 | Enter k=>if opaque k then [Start] else []
 | Leave k=>if opaque k then [Stop] else []
 | DocumentEdge | BlockEdge=>[Block]
 | Break _=>[]
 | Characters kind p n=>match receive bytes 0 kind p n with
   | None=>[] | Some r=>payload kind r bytes end
 end.
Definition commands bytes events:=flat_map (dispatch bytes) events.
Definition program (read:Reader) raw :=
 let bs:=ParserBytesProgram.encode raw in commands bs (delivered (parse read bs)).

(* The optimized loop may omit a normal fragment without '[' while
   there is no stack. Neither a decoded entity nor raw parentheses create
   a new obligation in that state. *)

Theorem actual_counts read raw :
 let '(fs,d):=run [enter] (fun _=>0) (program read raw) in forall p,live fs p<=d p.
Proof. apply no_underflow. Qed.
