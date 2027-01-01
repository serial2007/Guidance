(* The C++ marker pass reads one immutable spelling. No end position or
   "already masked" predicate is supplied to any of these searches. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor Rank Balance Restriction
 ScopeProgram ScopeNative ScopeBoundaries SourceLex SourceMarkup MathKernel
 MathProgram RawLocations HtmlProgram.
Require HtmlKernel InlineScope.
Open Scope md_scope.
Set Implicit Arguments.

Lemma or_assoc a b c : orb (orb a b) c=orb a (orb b c).
Proof. now destruct a,b,c. Qed.
Lemma same_white c : HtmlKernel.white c=white c.
Proof.
 unfold HtmlKernel.white,white,ContainerProgram.horizontal,between.
 now rewrite !or_assoc.
Qed.
Lemma same_boundary s :
 match s with []=>HtmlKernel.tagEdge true 0
 | x::_=>HtmlKernel.tagEdge false x end=tagBoundary s.
Proof.
 destruct s as [|x t];[reflexivity|]. unfold HtmlKernel.tagEdge.
 rewrite same_white. cbn [orb tagBoundary]. now rewrite or_assoc.
Qed.
Lemma same_css st :
 match st with
 | Plain _ q=>HtmlKernel.eligible false true false (negb (Nat.eqb q 0))
 | Failed=>HtmlKernel.eligible true false false false
 | Slash _=>HtmlKernel.eligible false false true false
 | _=>HtmlKernel.eligible false false false false
 end=eligible st.
Proof. destruct st;try reflexivity. now destruct quote. Qed.
Lemma string_owns stack q t : q<>0 ->
 ending (Plain stack q) t=false /\ restart (Plain stack q) t=false.
Proof. destruct q;[contradiction|now split]. Qed.
Lemma comment_owns stack star t :
 ending (Comment stack star) t=false /\ restart (Comment stack star) t=false.
Proof. now split. Qed.
Lemma escape_owns stack q t :
 ending (Escape stack q) t=false /\ restart (Escape stack q) t=false.
Proof. now split. Qed.

(* No unquoted '<' or blank line is crossed to borrow a closer.
   Backslashes are ordinary units in the HTML attribute grammar. *)
Definition blankEdge c t := andb (Nat.eqb c LF) (headIs (Nat.eqb LF) t).
Definition nextQuote q c :=
 if Nat.eqb q 0 then (if quoted c then c else 0)
 else if Nat.eqb c q then 0 else q.
Inductive TagEnd : nat->Text->nat->Prop :=
 | Finish rest : TagEnd 0 (62::rest) 0
 | More q c t n : blankEdge c t=false ->
   (q=0 -> c<>60 /\ c<>62) ->
   TagEnd (nextQuote q c) t n -> TagEnd q (c::t) (S n).

Lemma attributes_exact t : forall q n,findUnquoted 62 q t=Some n <-> TagEnd q t n.
Proof.
 split.
 - revert q n. induction t as [|c t IH];intros q n;[discriminate|].
   cbn [findUnquoted]. fold (blankEdge c t). destruct (blankEdge c t) eqn:E;[discriminate|].
   destruct q as [|q].
   + cbn [Nat.eqb]. destruct (Nat.eqb c 62) eqn:K.
     * apply eqb_true in K. subst c. intro H;injection H as H. subst n. constructor.
     * destruct (Nat.eqb c 60) eqn:L;[discriminate|].
       destruct (findUnquoted _ _ _) as [m|] eqn:A;[|discriminate].
       intro H;injection H as H. subst n. constructor;[exact E| |now apply IH].
       intro. split;intro V;subst c;discriminate.
   + change (bump 1 (findUnquoted 62 (nextQuote (S q) c) t)=Some n -> TagEnd (S q) (c::t) n).
     destruct (findUnquoted _ _ _) as [k|] eqn:V;[|discriminate].
     intro H;injection H as H. subst n. constructor;[exact E|discriminate|now apply IH].
 - intro H. induction H as [rest|q c rest n B D T IH];[reflexivity|].
   cbn [findUnquoted]. fold (blankEdge c rest). rewrite B.
   destruct q as [|q].
   + destruct (Nat.eqb c 62) eqn:E62, (Nat.eqb c 60) eqn:E60;
       try solve [apply eqb_true in E62;exfalso;exact (proj2 (D eq_refl) E62)
                 |apply eqb_true in E60;exfalso;exact (proj1 (D eq_refl) E60)].
     change (bump 1 (findUnquoted 62 (nextQuote 0 c) rest)=Some (S n)). now rewrite IH.
   + change (bump 1 (findUnquoted 62 (nextQuote (S q) c) rest)=Some (S n)). now rewrite IH.
Qed.
Lemma attributes_bound q t n : TagEnd q t n -> n<length t.
Proof. intro H. induction H;cbn [length];[apply le_n_S,le_0_n|now apply le_n_S]. Qed.

Lemma consumed n m : n<=m -> m-n+n=m.
Proof.
 revert m. induction n as [|n IH];intros [|m] L;try solve [inversion L].
 - reflexivity.
 - now rewrite <-plus_n_O.
 - change (m-n+S n=S m). rewrite <-plus_n_Sm. now rewrite (IH m (le_S_n _ _ L)).
Qed.
Lemma skip_count (s:Text) i : i<=length s -> i+length (skipn i s)=length s.
Proof.
 revert i. induction s;intros [|i] H;try reflexivity;[inversion H|].
 change (S (i+length (skipn i s))=S (length s)). now rewrite IHs by now apply le_S_n.
Qed.
Lemma dropped p (s:Text) : length (dropWhile p s)<=length s.
Proof.
 induction s as [|c s IH];[apply le_n|]. cbn [dropWhile]. destruct (p c);[apply le_S|];auto.
Qed.
Lemma folded_length s : length (lowerText s)=length s.
Proof. apply map_length. Qed.
Lemma stylesheet_bound s i : i<=length s ->
 i<=extended s i /\ extended s i<=length s.
Proof.
 intro L. unfold extended.
 destruct (sheetEnd _ _) as [[n k]|] eqn:E;[|now split].
 split;[apply plus_left|].
 pose proof (@sheet_spelling _ _ _ _ E) as [front [spaces [tail [T [A [B _]]]]]].
 assert (K:n+k<=length (lowerText (skipn i s))).
 { rewrite T,<-A,B,!length_app. apply plus_both;[apply le_n|].
   change (8+length spaces<=7+(length spaces+S (length tail))).
   rewrite <-plus_n_Sm. change (7+S (length spaces)<=7+S (length spaces+length tail)).
   apply plus_both;[apply le_n|apply le_n_S,plus_left]. }
 rewrite folded_length in K.
 eapply trans;[apply plus_both;[apply le_n|exact K]|].
 rewrite (skip_count _ L). apply le_n.
Qed.
Lemma element_bound s stop :
 element s=Some stop -> 0<stop /\ stop<=length s.
Proof.
 unfold element. cbn zeta.
 set (t:=dropWhile _ _). set (i:=length s-length t).
 destruct (andb _ (headIs _ t));[|discriminate].
 destruct (findUnquoted _ _ _) as [n|] eqn:A;[|discriminate].
 apply attributes_exact in A. apply attributes_bound in A.
 assert (I:length t<=length s).
 { unfold t. eapply trans;[apply dropped|]. destruct s;cbn;auto. }
 assert (E:i+length t=length s) by (apply consumed;exact I).
 assert (L:i+S n<=length s) by (rewrite <-E;apply plus_both;auto).
 assert (P:0<i+S n) by (rewrite <-plus_n_Sm;apply le_n_S,le_0_n).
 intro H. injection H as H. subst stop. destruct (andb _ _);[|now split].
 destruct (stylesheet_bound s L). split;[eapply trans;eassumption|assumption].
Qed.
Lemma literal_bound a z s stop : starts a s=true -> a<>[] -> z<>[] ->
 literal a z s=Some stop -> 0<stop /\ stop<=length s.
Proof.
 intros A O Z. apply prefix_exact in A as [rest ->].
 unfold literal. rewrite drop_prefix. destruct (rawEnd a z rest) as [n|] eqn:E;[|discriminate].
 apply (raw_location a rest n Z) in E as [front [tail [-> [<- _]]]].
 intro H. injection H as H. subst stop. split.
 - destruct a;[contradiction|]. apply le_n_S,le_0_n.
 - rewrite !length_app,<-!assoc. apply plus_both;[apply le_n|].
   apply plus_both;[apply le_n|apply plus_left].
Qed.
Theorem extent_bound s n : extent s=Some n -> 0<n /\ n<=length s.
Proof.
 unfold extent. cbn zeta.
 repeat match goal with
 | |- (if starts ?key ?text then _ else _)=_ -> _ =>
   let H:=fresh in destruct (starts key text) eqn:H;
     [intro T;rewrite <-(folded_length s);eapply literal_bound;[exact H|discriminate| |exact T]|]
 end; try discriminate. apply element_bound.
Qed.
Lemma decision_bound c t : snd (decision c t)<=length t.
Proof.
 unfold decision. destruct (Nat.eqb c 60).
 - destruct (extent (c::t)) as [[|n]|] eqn:E;try apply le_0_n.
   exact (le_S_n _ _ (proj2 (extent_bound _ E))).
 - destruct t;[apply le_n|]. cbn [isEmpty negb andb snd].
   destruct (quotesNext _ _);[apply le_n_S|];apply le_0_n.
Qed.

(* This derivation follows the entire source, so a quote or comment
   cannot be visited again starting inside an earlier owner. *)
Inductive Ownership : Text->list bool->Prop :=
 | End : Ownership [] []
 | Claim c t keep k rest :
     decision c t=(keep,k) ->
     Ownership (skipn k t) rest ->
     Ownership (c::t) (keep::map (fun _=>keep) (firstn k t)++rest).
Theorem unique_regions s a : Ownership s a -> forall b,Ownership s b -> a=b.
Proof.
 intro D. induction D;intros b E;inversion E;subst;[reflexivity|].
 match goal with A:decision _ _=_, B:decision _ _=_|-_=>rewrite A in B;injection B as X Y;subst end.
 f_equal. f_equal. now apply IHD.
Qed.
Theorem complete_regions n : forall s,length s<=n -> Ownership s (flags n s).
Proof.
 induction n as [|n IH];intros [|c t] L;try constructor;try solve [inversion L].
 cbn [flags]. pose proof (decision_bound c t) as B. destruct (decision c t) as [b k] eqn:E.
 apply Claim;[exact E|]. apply IH.
 eapply trans;[|exact (le_S_n _ _ L)].
 pose proof (@skip_count t k B) as V. change (length (skipn k t)<=length t). rewrite <-V. rewrite comm. apply plus_left.
Qed.
Lemma regions_length s bits : Ownership s bits -> length bits=length s.
Proof.
 intro D. induction D;[reflexivity|].
 cbn [length]. rewrite length_app,map_length,IHD,<-length_app,take_drop. reflexivity.
Qed.
Lemma coat_length s bits : length (coat s bits)=length s.
Proof. revert bits. induction s;intros [|b t];try reflexivity;cbn;auto. Qed.
Lemma no_tag s : any (Nat.eqb 60) s=false ->
 forall bits, Ownership s bits -> coat s bits=s.
Proof.
 intros H bits D. induction D;[reflexivity|].
 cbn [any] in H. destruct (Nat.eqb 60 c) eqn:C;[discriminate|].
 assert (Z:Nat.eqb c 60=false).
 { destruct (Nat.eqb c 60) eqn:E;[|reflexivity]. apply eqb_true in E. subst. discriminate. }
 unfold decision in H0. rewrite Z in H0. injection H0 as F G. subst keep k.
 cbn [coat masked andb]. f_equal. destruct (andb _ (quotesNext _ _)) eqn:E.
 - destruct t as [|x t];[discriminate|].
   cbn [any] in H. destruct (Nat.eqb 60 x);[discriminate|].
   cbn [firstn map app coat masked andb]. cbn [skipn] in IHD. now rewrite IHD.
 - exact (IHD H).
Qed.
Lemma no_math s bits : any (Nat.eqb 36) s=false -> any (Nat.eqb 92) s=false ->
 coat s bits=s.
Proof.
 revert bits. induction s as [|x s IH];intros [|b t] A B;try reflexivity.
 cbn [any] in A,B. destruct (Nat.eqb 36 x) eqn:D;[discriminate|].
 destruct (Nat.eqb 92 x) eqn:L;[discriminate|].
 assert (K:HtmlKernel.ink x=false).
 { unfold HtmlKernel.ink. destruct (Nat.eqb x 36) eqn:M.
   - apply eqb_true in M. subst. discriminate.
   - destruct (Nat.eqb x 92) eqn:W;[|reflexivity].
     apply eqb_true in W. subst. discriminate. }
 cbn [coat]. unfold masked. rewrite K,(IH t A B). now destruct b.
Qed.
Theorem fast_equivalent s : applyMask s=coat s (regions s).
Proof.
 unfold applyMask,bypass. destruct (any (Nat.eqb 60) s) eqn:A.
 - destruct (any (Nat.eqb 36) s) eqn:B,(any (Nat.eqb 92) s) eqn:C;try reflexivity.
   symmetry. now apply no_math.
 - cbn [negb orb]. symmetry. apply no_tag;[exact A|apply complete_regions,le_n].
Qed.
Theorem unique_mask s bits : Ownership s bits ->
 bits=regions s /\ length bits=length s /\ applyMask s=coat s bits.
Proof.
 intro H. assert (E:bits=regions s) by (eapply unique_regions;[exact H|apply complete_regions,le_n]).
 split;[exact E|]. split;[exact (regions_length H)|now rewrite E,fast_equivalent].
Qed.
Print Assumptions attributes_exact.
Print Assumptions extent_bound.
Print Assumptions unique_mask.

(* The mask is a length-preserving replacement. A $ or backslash at
   any position of any accepted owner is opaque. Even the unconsumed
   suffix is recomputed starting exactly at the verified stop. *)
Definition conceal c:=masked true c.
Lemma coat_append (l r:Text) f tail :
 coat (l++r) (map (fun _=>f) l++tail)=map (masked f) l++coat r tail.
Proof. induction l;cbn;[reflexivity|now rewrite IHl]. Qed.
Lemma full_bits s : Ownership s (regions s).
Proof. apply complete_regions,le_n. Qed.
Lemma take_n n (s:Text) : n<=length s -> length (firstn n s)=n.
Proof.
 revert s. induction n;intros [|c r] H;try reflexivity;[inversion H|].
 cbn [firstn length]. now rewrite IHn by now apply le_S_n.
Qed.
Theorem owner_extent t k : extent (60::t)=Some (S k) ->
 applyMask (60::t)=map conceal (60::firstn k t)++applyMask (skipn k t).
Proof.
 intro E. rewrite !fast_equivalent. pose proof (full_bits (60::t)) as H.
 assert (G:Ownership (60::t)
  (true::map (fun _=>true) (firstn k t)++regions (skipn k t))).
 { apply Claim;[unfold decision;rewrite E;reflexivity|apply full_bits]. }
 rewrite (unique_regions H G).
 change (coat (60::t) (map (fun _=>true) (60::firstn k t)++regions (skipn k t))=
      map (masked true) (60::firstn k t)++coat (skipn k t) (regions (skipn k t))).
 pose proof (coat_append (60::firstn k t) (skipn k t) true (regions (skipn k t))) as J.
 rewrite <-J. cbn [app]. now rewrite take_drop.
Qed.
Theorem hidden_syntax c next :
 openMath (conceal c) next=false /\ forall d m,closesMath d m (conceal c) next=false.
Proof.
 unfold conceal,masked,HtmlKernel.ink,openMath,closesMath.
 destruct (Nat.eqb c 36) eqn:D,(Nat.eqb c 92) eqn:B;
   split;try intros [] [];try reflexivity;cbn [andb orb];now rewrite ?D,?B.
Qed.
Theorem every_hidden u c v tail k :
 extent (60::u++c::v++tail)=Some (S k) -> k=length (u++c::v) ->
 let s:=applyMask (60::u++c::v++tail) in
 firstn 1 (skipn (S (length u)) s)=[conceal c] /\
 skipn (S k) s=applyMask tail.
Proof.
 intros E K. rewrite (owner_extent _ E). subst k.
 replace (u++c::v++tail) with ((u++c::v)++tail) by now rewrite <-app_assoc.
 rewrite keep_prefix,drop_prefix.
 split.
 - change (firstn 1 (skipn (length u) (map conceal (u++c::v)++applyMask tail))=[conceal c]).
   rewrite InlineScope.map_concat,<-app_assoc.
   pose proof (drop_prefix (map conceal u) (map conceal (c::v)++applyMask tail)) as L.
   now rewrite map_length in L;rewrite L.
 - change (skipn (length (u++c::v)) (map conceal (u++c::v)++applyMask tail)=applyMask tail).
   pose proof (drop_prefix (map conceal (u++c::v)) (applyMask tail)) as L.
   now rewrite map_length in L.
Qed.
Print Assumptions every_hidden.
