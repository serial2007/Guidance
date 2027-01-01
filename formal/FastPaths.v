(* Bypasses are justified by the same characters that can be changed by
   the full scanners. No property of the callback list is needed. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations SourceLex InlineProgram MathKernel MathProgram
 InlineScope HtmlProgram HtmlOwnership FastProgram.
Set Implicit Arguments.

Lemma none_or a b : orb a b=false -> a=false /\ b=false.
Proof. destruct a,b;intuition discriminate. Qed.
Lemma none_cons (p:nat->bool) c t : negb (any p (c::t))=true ->
 p c=false /\ negb (any p t)=true.
Proof. cbn [any]. now destruct (p c);[discriminate|auto]. Qed.
Lemma none_sides (p:nat->bool) x y :
 negb (any p (x++y))=true -> negb (any p x)=true /\ negb (any p y)=true.
Proof.
 induction x as [|c t IH];[now split|]. cbn [app any]. now destruct (p c);[discriminate|].
Qed.
Lemma damage_hidden s : skipDamage s=true -> skipBytes s=true.
Proof.
 induction s as [|c t IH];[reflexivity|]. intro H.
 destruct (@none_cons mayDamage c t H) as [D E].
 unfold mayDamage in D. do 4 apply none_or in D as [D _].
 unfold skipBytes. cbn [any]. rewrite D. exact (IH E).
Qed.
Lemma not_marker c : hiddenMarker c=false ->
 Nat.eqb c 60=false /\ Nat.eqb c 96=false /\ Nat.eqb c 36=false /\ Nat.eqb c 92=false.
Proof.
 unfold hiddenMarker. intro H. apply none_or in H as [H L]. apply none_or in H as [H D].
 apply none_or in H as [U T]. auto.
Qed.
Theorem projection_empty xs : skipBytes (originalUnits xs)=true ->
 shielded xs=originalUnits xs.
Proof.
 induction xs as [|[c a b] t IH];[reflexivity|]. intro H.
 destruct (@none_cons hiddenMarker c (originalUnits t) H) as [M R].
 destruct (not_marker _ M) as [_ [_ [D L]]].
 change (syntaxUnit a b c::shielded t=c::originalUnits t).
 unfold syntaxUnit,mathToken. rewrite M,D,L,(IH R). now destruct a,b.
Qed.
Lemma skipped_data s : skipBytes s=true ->
 any (Nat.eqb 60) s=false /\ mayMath s=false.
Proof.
 induction s as [|c t IH];[now split|]. intro H.
 destruct (@none_cons hiddenMarker c t H) as [M R].
 destruct (not_marker _ M) as [A [_ [D L]]]. destruct (IH R) as [T N].
 assert (B:Nat.eqb 60 c=false) by (destruct (Nat.eqb 60 c) eqn:E;[apply eqb_true in E;subst;discriminate|reflexivity]).
 cbn [any mayMath]. now rewrite D,L,B,T,N.
Qed.
Theorem fast_bytes xs :
 skipBytes (originalUnits xs)=true -> applyMask (shielded xs)=originalUnits xs.
Proof.
 intro H. rewrite (projection_empty xs H). unfold applyMask,bypass.
 rewrite (proj1 (skipped_data _ H)). reflexivity.
Qed.
Lemma math_here x tail :
 mayMath (x::tail)=orb (openMath x (peek tail)) (mayMath tail).
Proof. reflexivity. Qed.
Theorem math_skipped left c rest :
 mayMath (left++c::rest)=false -> openMath c (peek rest)=false.
Proof.
 induction left as [|u t IH];cbn [app];rewrite math_here;intro E;apply none_or in E;intuition.
Qed.
Theorem no_lexical_object left c rest :
 mayMath (left++c::rest)=false -> mathWidthAt (c::rest)=None.
Proof.
 intro E.
 unfold mathWidthAt. cbn [peek skipn]. now rewrite (math_skipped left c rest E).
Qed.

(* The MD4C damage reducer sees only row-local substrings of normal
   text. Show this for every such substring, not only a full row. *)
Lemma safe_piece s : skipDamage s=true ->
 rawFault s=false /\ (forall rank, brackets s rank=rank).
Proof.
 induction s as [|c t IH];[now split|]. intro H.
 destruct (@none_cons mayDamage c t H) as [D E].
 destruct (IH E) as [R B].
 unfold mayDamage in D. apply none_or in D as [D _]. apply none_or in D as [D Z].
 apply none_or in D as [D A]. apply none_or in D as [D _].
 destruct (not_marker _ D) as [_ [T [U _]]].
 split.
 - cbn [rawFault]. rewrite T,U,Z,R. destruct t as [|d rest];[reflexivity|].
   pose proof (@none_cons mayDamage d rest E) as [F _].
   unfold mayDamage in F. apply none_or in F as [F _]. apply none_or in F as [F _].
   apply none_or in F as [_ G]. rewrite G. now destruct (Nat.eqb c 33).
 - intro n. cbn [brackets]. unfold bracket. now rewrite Z,A,B.
Qed.
Theorem damage_skipped left mid right rank :
 skipDamage (left++mid++right)=true ->
 rawFault mid=false /\ brackets mid rank=rank /\ applyMask mid=mid /\ mayMath mid=false.
Proof.
 intro F. pose proof (proj2 (@none_sides mayDamage left _ F)) as G.
 pose proof (proj1 (@none_sides mayDamage mid right G)) as H.
 destruct (safe_piece mid H) as [R B].
 destruct (skipped_data mid (damage_hidden mid H)) as [A M].
 split;[exact R|]. split;[apply B|]. split;[unfold applyMask,bypass;now rewrite A|exact M].
Qed.
Print Assumptions fast_bytes.
Print Assumptions no_lexical_object.
Print Assumptions damage_skipped.
