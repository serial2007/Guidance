(* Lexical building blocks over the original UTF-16 units. String
   notation is for ASCII grammar terminals only, never for user input. *)
From Corelib Require Import Lists.ListDef Init.Byte.
Require Import EditRender StringEditor InlineProgram ContainerProgram MathProgram MathKernel.

Record ASCII := ascii { rawASCII:Text }.
Coercion rawASCII : ASCII >-> Text.
Definition lit (l:list byte) := ascii (map (fun b=>packByte b 0) l).
Definition dumpText (t:ASCII) := map (fun c=>lowByte (decodeUnit c)) (rawASCII t).
Declare Scope md_scope.
Delimit Scope md_scope with md.
String Notation ASCII lit dumpText : md_scope.
Open Scope md_scope.

Fixpoint same (a b:Text) :=
 match a,b with
 | [],[]=>true
 | x::xs,y::ys=>if Nat.eqb x y then same xs ys else false
 | _,_=>false
 end.
Definition starts (a s:Text) :=
 match stripStart a s with Some _=>true | _=>false end.
Fixpoint any {A} (p:A->bool) xs :=
 match xs with []=>false | x::rest=>if p x then true else any p rest end.
Definition member x := any (same x).
Definition between a b c := andb (Nat.leb a c) (Nat.leb c b).
Definition digit := between 48 57.
Definition letter c := orb (between 65 90 c) (between 97 122 c).
Definition lowerChar c := if between 65 90 c then c+32 else c.
Definition lowerText := map lowerChar.
Definition white c := orb (horizontal c) (orb (between 10 13 c)
 (orb (Nat.eqb c 133) (orb (Nat.eqb c 160) (orb (Nat.eqb c 5760)
 (orb (between 8192 8202 c) (orb (between 8232 8233 c)
 (orb (Nat.eqb c 8239) (orb (Nat.eqb c 8287) (Nat.eqb c 12288))))))))).
Fixpoint backwards (s acc:Text) :=
 match s with []=>acc | c::rest=>backwards rest (c::acc) end.
Definition reverseText s := backwards s [].
Fixpoint dropWhile (p:nat->bool) (s:Text) :=
 match s with []=>[] | c::rest=>if p c then dropWhile p rest else s end.
Definition leftTrim := dropWhile white.
Definition trim s := reverseText (leftTrim (reverseText (leftTrim s))).
Definition prefixWhile p (s:Text) := firstn (length s - length (dropWhile p s)) s.
Definition headIs p (s:Text) : bool :=
 match s with []=>false | c::_=>p c end.
Definition isEmpty {A} (xs:list A) := match xs with []=>true | _=>false end.
Definition blank s := isEmpty (leftTrim s).
Fixpoint countIf (p:nat->bool) (s:Text) :=
 match s with []=>0 | c::rest=>if p c then S (countIf p rest) else countIf p rest end.
Definition breaks := countIf (Nat.eqb LF).
Definition escapedWidth (s:Text) :=
 match s with 92::c::_=>if quotesNext 92 c then 2 else 1 | _=>1 end.
Fixpoint findText (pattern s:Text) : option nat :=
 match s with []=>None | _::rest=>
 if starts pattern s then Some 0 else bump 1 (findText pattern rest) end.
(* An HTML attribute quote closes at the next matching quote. Backslashes
   have escape semantics inside CSS, not in the surrounding HTML. *)
Fixpoint findUnquoted (close quote:nat) (s:Text) : option nat :=
 match s with
 | []=>None
 | c::rest=>
   if andb (Nat.eqb c LF) (headIs (Nat.eqb LF) rest) then None else
   if (Nat.eqb quote 0) then
     if Nat.eqb c close then Some 0
     else if Nat.eqb c 60 then None
     else bump 1 (findUnquoted close (if ScopeProgram.quoted c then c else 0) rest)
   else bump 1 (findUnquoted close (if Nat.eqb c quote then 0 else quote) rest)
 end.
(* The opening bracket was consumed. A backslash only quotes its peer. *)
Fixpoint balanced (a z n:nat) (s:Text) : option nat :=
 match s with
 | []=>None
 | 92::_::tail=>bump 2 (balanced a z n tail)
 | c::rest=>
   if Nat.eqb c z then match n with
     | 0=>Some 0 | S k=>bump 1 (balanced a z k rest) end
   else bump 1 (balanced a z (if Nat.eqb c a then S n else n) rest)
 end.
Fixpoint equalRun c (s:Text) :=
 match s with
 | []=>0 | x::tail=>if Nat.eqb c x then S (equalRun c tail) else 0
 end.
(* Exact run width. Do not allow a prefix of a longer run to close a span. *)
Fixpoint codeEnd width seen pos (s:Text) :=
 match s with
 | []=>if Nat.eqb seen width then Some (pos-seen) else None
 | c::tail=>if Nat.eqb c 96 then codeEnd width (S seen) (S pos) tail
            else if Nat.eqb seen width then Some (pos-seen) else codeEnd width 0 (S pos) tail
 end.
Definition codeWidth s :=
 let n:=equalRun 96 s in
 if Nat.eqb n 0 then None else
 match codeEnd n 0 0 (skipn n s) with
 | None=>None | Some k=>Some (n+k+n)
 end.
Definition mathWidthAt s :=
 let a:=peek s in let b:=peek (skipn 1 s) in
 if openMath a b then
   let d:=Nat.eqb a 36 in let m:=displayMath a b in
   let n:=mathWidth d m in let rest:=skipn n s in
   match closeAt d m rest with
   | Some k=>if blank (firstn k rest) then None else Some (n+k+n)
   | None=>None end
 else None.

(* Consumption is always bounded by the actual suffix, even on an
   unfinished token. Its spelling is never reconstructed from a style. *)
Definition widthOf s n := Nat.min (length (s:Text)) (S (n-1)).
Lemma width_progress c s n : exists k, widthOf (c::s) n=S k.
Proof. unfold widthOf. cbn [length Nat.min]. eexists. reflexivity. Qed.
