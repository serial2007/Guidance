(* Byte-accurate link between MD4C delivery and the scoped punctuation
   machine. The capture contains no caller-supplied bracket decisions. *)
From Corelib Require Import Lists.ListDef Init.Nat.
Require Import EditRender Operations StringEditor Rank Balance MathProgram ScopeBoundaries
 InlineProgram InlineScope SourceLex SourceMarkup CallbackProgram CallbackRows
 EscapeKernel EscapeProgram EscapeOwnership.
Require NativeEntities ImageTarget ParserBytesProgram.

Fixpoint leadingSlashes s:=
 match s with []=>0 | c::t=>if Nat.eqb c 92 then S (leadingSlashes t) else 0 end.
Definition escaped prefix :=
 Nat.odd (leadingSlashes (reverseText prefix)).
Definition quoted prefix c count :=
 andb (andb (Nat.eqb count 1) (negb (Nat.eqb c 92))) (escaped prefix).
Lemma slash_step left :
 leadingSlashes (reverseText (left++[92]))=S (leadingSlashes (reverseText left)).
Proof. rewrite ImageTarget.back_join. reflexivity. Qed.
Lemma parity left :
 escaped (left++[92])=negb (escaped left).
Proof.
 unfold escaped. rewrite slash_step. unfold Nat.odd. destruct (leadingSlashes _) as [|n];[reflexivity|].
 assert (flip:forall n, Nat.even (S n)=negb (Nat.even n)).
 { intro m. induction m as [|m IH];[reflexivity|].
   change (Nat.even m=negb (Nat.even (S m))). rewrite IH. now destruct (Nat.even m). }
 now rewrite flip.
Qed.
Theorem paired_slashes n prefix :
 escaped (prefix++slashPairs n)=escaped prefix /\
 escaped ((prefix++slashPairs n)++[92])=negb (escaped prefix).
Proof.
 rewrite parity. assert (A:forall p,escaped (p++slashPairs n)=escaped p).
 { clear prefix. induction n as [|n IH];intro p;[cbn [slashPairs];now rewrite append_nil|].
   change (escaped (p++[92]++[92]++slashPairs n)=escaped p).
   rewrite !app_assoc,IH,!parity. now destruct (escaped p). }
 now rewrite A.
Qed.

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
Theorem bypass_empty c n : Nat.eqb c 91=false ->
 feed [] n c true false=([],n).
Proof.
 intro N. unfold feed,action,step,pending,owes,label,inLabel. rewrite N.
 now destruct (opener c).
Qed.
Theorem entity_inert c n : feed [] n c false false=([],n).
Proof. unfold feed,action,step,pending,owes,label. now destruct (opener c). Qed.
Theorem structural_exclusion bytes k p n :
 k<>NormalText -> k<>EntityText ->
 dispatch bytes (Characters k p n)=[].
Proof.
 intros H B. cbn [dispatch]. destruct (receive _ _ _ _ _);[|reflexivity].
 now destruct k.
Qed.
Lemma commands_append bytes a b :
 commands bytes (a++b)=commands bytes a++commands bytes b.
Proof.
 induction a;[reflexivity|]. unfold commands in *. cbn [app flat_map]. now rewrite IHa,app_assoc.
Qed.
Lemma run_append a b : forall fs d,
 run fs d (a++b)=let '(ys,n):=run fs d a in run ys n b.
Proof.
 induction a as [|e a IH];intros fs d;[reflexivity|].
 cbn [app run]. destruct (update fs d e). apply IH.
Qed.
Theorem code_isolation bytes p n left right fs d :
 run fs d (commands bytes (left++Enter InlineCode::Characters CodeText p n::Leave InlineCode::right))=
 run fs d (commands bytes (left++right)).
Proof.
 rewrite !commands_append,!run_append.
 destruct (run fs d (commands bytes left)) as [ys m].
 change (run ys m (Start::(dispatch bytes (Characters CodeText p n)++Stop::commands bytes right))=
          run ys m (commands bytes right)).
 rewrite structural_exclusion by discriminate. reflexivity.
Qed.
Theorem actual_counts read raw :
 let '(fs,d):=run [enter] (fun _=>0) (program read raw) in forall p,live fs p<=d p.
Proof. apply no_underflow. Qed.
Print Assumptions paired_slashes.
Print Assumptions code_isolation.
Print Assumptions actual_counts.
