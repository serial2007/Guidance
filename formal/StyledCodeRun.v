(* Carry actual left/right lexical state through both optional marks.
   Wrappers are never stripped before the inner code is recognized. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor NativeEdit Rank Balance Bridge
 ScopeBoundaries SourceLex SourceMarkup SourceLayers FenceLexer CodeSpanProgram
 CodePayload CodeSpan CodeStream EmphasisProgram.
Require MathProgram MarkFrames ImageTarget.
Definition incoming (p:option nat):=match p with None=>false|Some c=>negb (white c) end.
Definition outgoing t:=headIs (fun x=>negb (white x)) t.
Definition trace refs prev w rest ts last :=
 forall n,length (w++rest)<=n ->
 exists k,length rest<=k /\ lex n refs prev (w++rest)=ts++lex k refs last rest.
Lemma atom refs prev raw rest action :
 raw<>[] -> nextToken refs prev (raw++rest)=take (length raw) action ->
 trace refs prev raw rest [tokenAt raw action] (Some (MathProgram.peek (reverseText raw))).
Proof.
 intros N H [|n] B;[destruct raw;[contradiction|inversion B]|].
 rewrite (@take_one _ _ _ _ _ _ N H). exists n. split;[exact (@remaining _ _ _ N B)|reflexivity].
Qed.
Lemma seq refs prev middle last left right rest a b:
 trace refs prev left (right++rest) a middle ->
 trace refs middle right rest b last ->
 trace refs prev (left++right) rest (a++b) last.
Proof.
 intros L R n H. rewrite <-app_assoc in H|-*. destruct (L n H) as [k [K E]].
 destruct (R k K) as [m [M F]]. exists m. now rewrite E,F,app_assoc.
Qed.
Definition other c rest:=headIs (Nat.eqb c) rest=false.
Definition Unit c w (ts:bool->bool->list Token):=
 (exists t,w=c::t) /\
 forall refs prev rest,other c rest ->
 trace refs prev w rest (ts (incoming prev) (outgoing rest)) (Some c).
Definition bare more s (_ _:bool):=[tokenAt (writeCode more s) (CodeRun s)].
Lemma code_unit more s: Unit 96 (writeCode more s) (bare more s).
Proof.
 assert (A:exists t,writeCode more s=96::t)
   by (unfold writeCode,fence;destruct (any _ _);eexists;reflexivity).
 split;[exact A|]. intros refs prev rest B.
 pose proof (@atom refs prev (writeCode more s) rest (CodeRun s)
   ltac:(destruct A as [t ->];discriminate) (@code_round_trip refs prev more s rest B)) as E.
 pose proof (code_end more s) as F. unfold ends,begins,headIs,tick in F.
 destruct (reverseText _) as [|x t];[discriminate|]. apply eqb_true in F. now subst.
Qed.
Definition proper c n:=(c=42 /\ MarkFrames.normal n) \/ (c=126 /\ n=2).
Definition decorated c n (ts:bool->bool->list Token) a b :=
 MarkFrames.mark c n true a::ts true true++[MarkFrames.mark c n b true].
Lemma delimiter refs prev rest c n: proper c n ->other c rest ->
 (incoming prev=true \/ outgoing rest=true) ->
 trace refs prev (copies n c) rest
   [MarkFrames.mark c n (outgoing rest) (incoming prev)] (Some c).
Proof.
 intros P B H.
 assert (D:MathProgram.peek (reverseText (copies n c))=c).
 { destruct P as [[-> [-> | [-> | ->]]]|[-> ->]];reflexivity. }
 assert (K:length (copies n c)=n) by (destruct P as [[-> [-> | [-> | ->]]]|[-> ->]];reflexivity).
 assert (A:equalRun c (copies n c++rest)=n).
 { unfold other in B. destruct rest as [|x t];[destruct P as [[-> [-> | [-> | ->]]]|[-> ->]];reflexivity|].
   cbn [headIs] in B. destruct P as [[-> [-> | [-> | ->]]]|[-> ->]];
     cbn [copies app equalRun];rewrite !self_equal,B;reflexivity. }
 assert (E:skipn n (copies n c++rest)=rest) by (rewrite <-K at 1;apply drop_prefix).
 unfold MarkFrames.mark. replace (Some c) with (Some (MathProgram.peek (reverseText (copies n c)))) by now rewrite D.
 apply atom.
 - destruct P as [[-> [-> | [-> | ->]]]|[-> ->]];discriminate.
 - rewrite K. unfold nextToken.
   destruct P as [[-> [-> | [-> | ->]]]|[-> ->]];
     cbn [copies app] in A,E|-*;rewrite A;cbn [skipn];
     fold (incoming prev);fold (outgoing rest);
     destruct H as [H|H];rewrite H;try destruct (incoming prev);reflexivity.
Qed.

Definition wrapPair c n w:=copies n c++w++copies n c.
Lemma wrapper inside w ts c n :
 Unit inside w ts ->white inside=false -> Nat.eqb c inside=false -> proper c n ->
 Unit c (wrapPair c n w) (decorated c n ts).
Proof.
 intros [[t T] U] V C P.
 assert (N:exists k,n=S k) by (destruct P as [[_ [-> | [-> | ->]]]|[_ ->]];eexists;reflexivity).
 destruct N as [k ->]. split;[eexists;reflexivity|].
 intros refs prev rest D.
 assert (B:white c=false) by (destruct P as [[-> _]|[-> _]];reflexivity).
 assert (A:outgoing ((w++copies (S k) c)++rest)=true) by
   (rewrite T;cbn [app outgoing headIs];now rewrite V).
 pose proof (delimiter refs prev ((w++copies (S k) c)++rest) c (S k) P
     ltac:(rewrite T;exact C) (or_intror A)) as L.
 pose proof (U refs (Some c) (copies (S k) c++rest)
     ltac:(unfold other;cbn [copies app headIs];destruct (Nat.eqb inside c) eqn:M;[apply eqb_true in M;subst;rewrite self_equal in C;discriminate|reflexivity])) as M.
 assert (D0:incoming (Some inside)=true) by (cbn [incoming];now rewrite V).
 pose proof (delimiter refs (Some inside) rest c (S k) P D (or_introl D0)) as R.
 rewrite A in L. cbn [incoming] in R. rewrite V in R.
 assert (J:outgoing (copies (S k) c++rest)=true) by (cbn [outgoing headIs copies app];now rewrite B).
 cbn [incoming] in M. rewrite B,J in M.
 exact (seq _ _ _ _ _ _ _ _ _ L (seq _ _ _ _ _ _ _ _ _ M R)).
Qed.
Lemma read_unit c w ts refs :Unit c w ts ->tokens refs w=ts false false.
Proof.
 intros [_ U]. destruct (U refs None [] eq_refl (length w)
    ltac:(rewrite append_nil;constructor)) as [k [_ T]].
 rewrite append_nil in T. unfold tokens. rewrite T. destruct k;apply append_nil.
Qed.
Definition starCount m:=(if bold m then 2 else 0)+(if italic m then 1 else 0).
Definition marked m more s :=
 let inner:=if Nat.eqb (starCount m) 0 then bare more s else decorated 42 (starCount m) (bare more s) in
 if strike m then decorated 126 2 inner else inner.
Theorem read_wrapped m more s refs :
 tokens refs (wrap m (writeCode more s))=marked m more s false false.
Proof.
 pose proof (code_unit more s) as C.
 assert (D:proper 126 2) by (right;now split).
 assert (K:starCount m=0 \/ MarkFrames.normal (starCount m)).
 { destruct m as [[] [] []];unfold starCount,MarkFrames.normal;cbn;auto. }
 unfold wrap,stars,deletion,marked. fold (starCount m).
 destruct K as [E|E].
 - rewrite E. destruct (strike m).
   + exact (read_unit _ _ _ refs (wrapper 96 _ _ 126 2 C eq_refl eq_refl D)).
   + cbn [copies app]. rewrite !append_nil. exact (read_unit _ _ _ refs C).
 - assert (B:Nat.eqb (starCount m) 0=false).
   { destruct E as [-> | [-> | ->]];reflexivity. }
   rewrite B.
   pose proof (wrapper 96 _ _ 42 _ C eq_refl eq_refl (or_introl (conj eq_refl E))) as S.
   destruct (strike m).
   + rewrite (app_assoc (writeCode more s) (copies (starCount m) 42)).
     rewrite (app_assoc (copies (starCount m) 42)).
     exact (read_unit _ _ _ refs (wrapper 42 _ _ 126 2 S eq_refl eq_refl D)).
   + rewrite append_nil. exact (read_unit _ _ _ refs S).
Qed.
Print Assumptions read_wrapped.

Definition desired (m:Marks):list Style:=
 (if italic m then [MarkdownMark 42 1] else [])++
 (if bold m then [MarkdownMark 42 2] else [])++
 (if strike m then [MarkdownMark 126 2] else []).
Theorem exact_run m more s refs :
 let state:=inspect refs (wrap m (writeCode more s)) in
 held state=[] /\ faults state=[] /\
 ink state=[inkOf 0 (desired m) (CodeRun s)].
Proof.
 unfold inspect. rewrite read_wrapped.
 destruct m as [[] [] []];repeat split;reflexivity.
Qed.
Print Assumptions exact_run.

Require Emphasis SeamReparse.
Definition native heading heavy slanted deleted more s :=
 let m:=applied heading heavy slanted deleted in
 let inside_:=payload more s in
 let extra:=if any (Nat.eqb 96) inside_ then 1 else 0 in
 inlineCode (Emphasis.wrapArgs (Emphasis.nativeMask m)) extra (insideCode inside_).
Theorem delivered heading heavy slanted deleted more s read :
 let m:=applied heading heavy slanted deleted in
 let raw:=native heading heavy slanted deleted more s in
 let live:=inspect (SeamReparse.names read raw) raw in
 held live=[] /\ faults live=[] /\ ink live=[inkOf 0 (desired m) (CodeRun s)] /\
 SeamReparse.Reparsed read raw.
Proof.
 intros m raw live.
 assert (E:raw=wrap m (writeCode more s)).
 { unfold raw,native,inlineCode. rewrite (proj2 (Emphasis.native_flags _)).
   unfold writeCode,fence,codeSpan. cbv zeta. now destruct (any _ _). }
 unfold live. rewrite E.
 destruct (exact_run m more s (SeamReparse.names read (wrap m (writeCode more s)))) as [A [B D]].
 exact (conj A (conj B (conj D (SeamReparse.rebuilt _ _)))).
Qed.
Print Assumptions delivered.
