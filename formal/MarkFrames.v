(* A complete run closes precisely the frames it opened. For the nested
   writer a star group may have a pending strike, and HTML and link
   frames are barriers. Marks cannot consume a parent of the same kind. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering NativeEdit ScopeBoundaries SourceLex
 SourceMarkup SourceLayers FenceLexer StyleFrames.
Require CodeStream EmphasisGroups.
Set Implicit Arguments.
Definition different c stack :=
 match stack with
 | pending (MarkdownMark d _) _::_=>Nat.eqb d c=false
 | _=>True end.
Definition normal n:=n=1 \/ n=2 \/ n=3.
Definition mark c n o e:=tokenAt (copies n c) (Toggle c n o e).
Lemma seen c n body later a:
 any (canClose c n) (body++mark c n a true::later)=true.
Proof.
 induction body as [|x t IH].
 - cbn [app any canClose mark instruction]. now rewrite self_equal,leb_refl.
 - cbn [app any]. now destruct (canClose c n x).
Qed.
Lemma opening u st c n body later a e :
 normal n -> different c (held st) ->
 let next:=step u (mark c n true e) (body++mark c n a true::later) st in
 held next=pushMarks c n (cursor st) (held st) /\ faults next=faults st.
Proof.
 destruct st as [i h f z r]. intros K D next. unfold next,step. cbn [mark slice instruction held faults cursor].
 cbn [held] in D.
 assert (Z:forall links pos,consumeMarks c n pos h links=None /\ closingPart c n pos h links=(n,h,links)).
 { intros links pos. destruct h as [|[m q] t];[destruct K as [->|[->| ->]];now split|].
   destruct m;try solve [destruct K as [->|[->| ->]];now split].
   cbn [different] in D. destruct K as [->|[->| ->]];cbn [consumeMarks closingPart styleAtOpen];now rewrite D. }
 specialize (Z (connect i (i+breaks (copies n c)) z) (i+breaks (copies n c))) as [A B].
 pose proof (seen c n body later a) as V. unfold mark in V.
 rewrite A,B. unfold mark. destruct e;rewrite V;destruct K as [->|[->| ->]];now split.
Qed.
Lemma closing u i h f z r pos c n a later :
 normal n ->
 let next:=step u (mark c n a true) later (state i (pushMarks c n pos h) f z r) in
 held next=h /\ faults next=f.
Proof.
 intros [->|[->| ->]] next; unfold next,step; cbn [mark instruction pushMarks consumeMarks styleAtOpen];
 rewrite self_equal;cbn [andb Nat.leb Nat.sub consumeMarks styleAtOpen];rewrite ?self_equal;destruct h;now split.
Qed.

(* The condition on an outer frame is consumed before descending. *)
Definition balanced (c:nat) ts:=
 forall u st rest,different c (held st) ->
 exists out,scanTokens u st (ts++rest)=scanTokens u out rest /\ held out=held st /\ faults out=faults st.
Lemma group c n a e body : normal n -> preserves body ->
 balanced c (mark c n true e::body++[mark c n a true]).
Proof.
 intros N P u st rest D.
 set (last:=mark c n a true).
 set (initial:=step u (mark c n true e) (body++last::rest) st).
 destruct (P u initial (last::rest)) as [[i h f z r] [A [B C]]].
 destruct (@opening u st c n body rest a e N D) as [E F]. fold last initial in E,F.
 cbn [held faults] in B,C. rewrite E in B. rewrite F in C. subst h f.
 exists (step u last rest (state i (pushMarks c n (cursor st) (held st)) (faults st) z r)).
 split;[|apply closing,N].
 cbn [app scanTokens]. rewrite <-app_assoc. exact A.
Qed.
Lemma chain c a b:balanced c a -> balanced c b -> balanced c (a++b).
Proof.
 intros L R u st rest D. destruct (L u st (b++rest) D) as [m [E [H K]]].
 destruct (R u m rest ltac:(now rewrite H)) as [n [F [J T]]].
 exists n. now rewrite <-app_assoc,E,F,J,T,H,K.
Qed.
Theorem nested n body a b x y : normal n -> preserves body ->
 balanced 126 (mark 126 2 true a::mark 42 n true b::body++mark 42 n x true::[mark 126 2 y true]).
Proof.
 intros N P u st rest D.
 set (s:=mark 126 2 y true).
 set (inner:=mark 42 n true b::body++[mark 42 n x true]).
 set (after:=step u (mark 126 2 true a) (inner++s::rest) st).
 assert (T:normal 2) by (right;now left).
 destruct (@opening u st 126 2 inner rest y a T D) as [E F]. fold s after in E,F.
 assert (B:different 42 (held after)) by (rewrite E;reflexivity).
 destruct (@group 42 n x b body N P u after (s::rest) B) as [[i h f z r] [A [J K]]].
 fold inner in A. cbn [held faults] in J,K. rewrite E in J. rewrite F in K. subst h f.
 exists (step u s rest (state i (pushMarks 126 2 (cursor st) (held st)) (faults st) z r)).
 split;[|apply closing,T].
 replace (mark 126 2 true a::mark 42 n true b::body++mark 42 n x true::[mark 126 2 y true])
    with (mark 126 2 true a::inner++[s]) by (unfold inner,s;cbn [app];now rewrite <-app_assoc).
 cbn [app scanTokens]. unfold after,inner in A. cbn [app scanTokens] in A. rewrite <-!app_assoc in A |- *. exact A.
Qed.
Definition ink s:=headIs (fun x=>negb (white x)) s.
Definition leftInk prior:=match prior with None=>false|Some x=>negb (white x) end.
Lemma physical refs prior c n rest :
 (c=42 \/ c=126) -> normal n -> headIs (Nat.eqb c) rest=false ->
 (ink rest=true \/ leftInk prior=true) ->
 nextToken refs prior (copies n c++rest)=take n (Toggle c n (ink rest) (leftInk prior)).
Proof.
 intros C N R B.
 assert (K:equalRun c (copies n c++rest)=n).
 { assert (F:equalRun c rest=0).
   { destruct rest;[reflexivity|]. cbn [headIs] in R. cbn [equalRun]. now rewrite R. }
   clear -F. induction n;[exact F|]. cbn [copies app equalRun]. now rewrite self_equal,IHn. }
 assert (L:skipn n (copies n c++rest)=rest) by (clear;induction n;[reflexivity|exact IHn]).
 assert (M:orb (orb (leftInk prior) (ink rest)) (Nat.leb 2 n)=true)
   by (destruct B as [B|B];rewrite B;now destruct (leftInk prior)).
 unfold ink,leftInk in *. destruct C as [->| ->];destruct N as [->|[->| ->]];
   cbn [copies app] in K,L |- *;cbn [nextToken];rewrite K,L;now rewrite M.
Qed.
Print Assumptions nested.
Print Assumptions physical.
