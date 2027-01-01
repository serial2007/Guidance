(* The projected input is consulted only for eligibility. Neither
   the payload nor the bytes used for inverse edits come from it. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor Rank Balance Restriction Damage
 ScopeBoundaries SourceLex SourceMarkup MathKernel MathProgram MathScope
 InlineProgram InlineScope FormulaLocation FormulaWriterProgram FormulaCodec
 DelimiterCuts LocationLoop DelimiterCompetition MarkdownGrammar FormulaReceiptsProgram.
Set Implicit Arguments.

Lemma white_unchanged c a b : white (syntaxUnit a b c)=white c.
Proof.
 unfold syntaxUnit,hiddenMarker,mathToken.
 destruct (Nat.eqb c 60) eqn:H;[apply eqb_true in H;subst;now destruct a,b|].
 destruct (Nat.eqb c 96) eqn:T;[apply eqb_true in T;subst;now destruct a,b|].
 destruct (Nat.eqb c 36) eqn:D;[apply eqb_true in D;subst;now destruct a,b|].
 destruct (Nat.eqb c 92) eqn:S;[apply eqb_true in S;subst;now destruct a,b|].
 now destruct a,b.
Qed.
Lemma same_blank xs : SourceLex.blank (originalUnits xs)=SourceLex.blank (shielded xs).
Proof.
 unfold SourceLex.blank,leftTrim,originalUnits,shielded. induction xs as [|[c a b] xs IH];[reflexivity|].
 cbn [map dropWhile syntax unit markupRegion literalRegion]. unfold syntax. cbn [unit literalRegion markupRegion]. rewrite white_unchanged.
 now destruct (white c).
Qed.
Lemma prefix_map {A B} (f:A->B) k xs :
 firstn k (map f xs)=map f (firstn k xs).
Proof. revert xs. induction k;intros [|a xs];try reflexivity. cbn. now rewrite IHk. Qed.
Lemma suffix_map {A B} (f:A->B) k xs :
 skipn k (map f xs)=map f (skipn k xs).
Proof. revert xs. induction k;intros [|a xs];try reflexivity. cbn. now rewrite IHk. Qed.
Lemma same_payload_gate xs start n :
 SourceLex.blank (firstn n (skipn start (originalUnits xs)))=
 SourceLex.blank (firstn n (skipn start (shielded xs))).
Proof. unfold originalUnits,shielded. rewrite !suffix_map,!prefix_map. apply same_blank. Qed.

Lemma nonmath x y : openMath x y=false ->
 leading x y (openMath x y)<>MathStart.
Proof.
 intro H. rewrite H. unfold leading.
 repeat match goal with
 | |- context [if ?b then _ else _]=>destruct b
 end;discriminate.
Qed.
Theorem exact_emission xs :
 option_map width (issue (originalUnits xs) (shielded xs))=mathWidthAt (shielded xs).
Proof.
 unfold issue,mathWidthAt.
 set (x:=peek (shielded xs)). set (y:=peek (skipn 1 (shielded xs))).
 destruct (openMath x y) eqn:O.
 - pose proof (math_before_escape x y O) as L. rewrite O in L. rewrite L.
   destruct (closeAt _ _ _);[|reflexivity].
   rewrite same_payload_gate. now destruct (SourceLex.blank _).
 - pose proof (nonmath x y O) as N. rewrite O in N.
   destruct (leading x y false);try reflexivity;contradiction.
Qed.
Lemma raw_mark a b c : syntaxUnit a b c<>120 -> c=syntaxUnit a b c.
Proof. unfold syntaxUnit. destruct (andb a (hiddenMarker c)),(andb b (mathToken c));congruence. Qed.
Lemma markers xs :
 any (Nat.eqb 120) (shielded xs)=false -> originalUnits xs=shielded xs.
Proof.
 induction xs as [|u xs IH];[reflexivity|].
 change ((if Nat.eqb 120 (syntax u) then true else any (Nat.eqb 120) (shielded xs))=false ->
         unit u::originalUnits xs=syntax u::shielded xs).
 destruct (Nat.eqb 120 (syntax u)) eqn:H;[discriminate|].
 intro N. rewrite (IH N). f_equal. apply raw_mark.
 intro X. change (syntax u=120) in X. rewrite X in H. discriminate.
Qed.
Lemma issued_read d m body rest actual :
 SourceLex.blank body=false -> usable d m body=true ->
 issue actual (candidate d m body++rest)=
 let n:=mathWidth d m in let data:=firstn (length body) (skipn n actual) in
 if SourceLex.blank data then None else Some (item m (decodePayload (trim data)) (n+length body+n)).
Proof.
 intros B U.
 destruct (@opener_ok d m body rest B U) as [O E].
 destruct (@opener_is_recognized d m (body++endToken d m++rest) O) as [A [D [L R]]].
 apply (proj1 (exact_end d m body rest)) in E. apply first_close in E.
 assert (K:Nat.eqb (peek (beginToken d m++body++endToken d m++rest)) 36=d) by now destruct d,m.
 unfold candidate,issue. rewrite <-!app_assoc. rewrite (math_before_escape _ _ A),K,D,L,drop_prefix,E.
 reflexivity.
Qed.

(* The grammar must find the pair on the projection, while the receipt
   must carry the original, once-decoded payload. Neither stream supplies
   precomputed cuts. *)
Definition Owner xs receipt :=
 exists d m p raw rest saved,
   shielded xs=candidate d m p++rest /\
   originalUnits xs=candidate d m raw++saved /\
   length p=length raw /\ length rest=length saved /\
   First d m (p++endToken d m++rest) (length p) /\
   receipt=item m (decodePayload (trim raw)) (length (candidate d m raw)).

Theorem receipt_owner xs r :
 issue (originalUnits xs) (shielded xs)=Some r -> Owner xs r.
Proof.
 intro I. pose proof (exact_emission xs) as E. rewrite I in E. symmetry in E.
 change (mathWidthAt (shielded xs)=Some (width r)) in E.
 apply source_exact in E as [d [m [p [tail [W [B [K [F Z]]]]]]]].
 assert (U:usable d m p=true).
 { unfold usable. apply (proj2 (exact_end d m p tail)) in F. rewrite F.
   destruct d,m;try reflexivity. now rewrite (lit_false (K eq_refl eq_refl)). }
 pose proof W as G. unfold candidate in G. rewrite <-!app_assoc in G.
 destruct (divide xs _ _ G) as [a [s [R [A S]]]].
 destruct (divide s _ _ S) as [b [u [P [D T]]]].
 destruct (divide u _ _ T) as [c [z [C [J Y]]]].
 assert (L:originalUnits a=beginToken d m).
 { rewrite <-A. apply markers. rewrite A. now destruct d,m. }
 assert (M:originalUnits c=endToken d m).
 { rewrite <-J. apply markers. rewrite J. now destruct d,m. }
 assert (Q:length p=length (originalUnits b)) by (rewrite <-D;apply mask_positions).
 assert (V:SourceLex.blank (originalUnits b)=false) by (rewrite same_blank,D;exact B).
 assert (H:originalUnits xs=candidate d m (originalUnits b)++originalUnits z).
 { rewrite R,P,C. unfold originalUnits in *. rewrite !map_concat,L,M. unfold candidate. now rewrite <-!app_assoc. }
 exists d,m,p,(originalUnits b),tail,(originalUnits z).
 split;[exact W|]. split;[exact H|]. split;[exact Q|]. split.
 - rewrite <-Y. apply mask_positions.
 - split;[exact F|].
   rewrite W,H,issued_read in I by assumption.
   assert (X:mathWidth d m=length (beginToken d m)) by now destruct d,m.
   assert (O:mathWidth d m=length (endToken d m)) by now destruct d,m.
   unfold candidate in I |- *.
   cbn zeta in I. rewrite <-!app_assoc,Q,X,drop_prefix,keep_prefix,V in I.
   injection I as E. subst r. rewrite !length_app,<-X,<-O,assoc. reflexivity.
Qed.

Theorem exact_cut xs r (before:Text) :
 issue (originalUnits xs) (shielded xs)=Some r ->
 let address:=LocationLoop.object (length before) (length before+width r) in
 exists d raw after,
  let owned:=candidate d (displayed r) raw in
  complete address (before++originalUnits xs) before owned after /\
  payload r=decodePayload (trim raw).
Proof.
 intros H address. destruct (receipt_owner xs H) as [d [m [p [raw [rest [saved [_ [W [_ [_ [_ E]]]]]]]]]]].
 subst r. exists d,raw,saved.
 cbn [displayed payload]. split;[|reflexivity].
 rewrite W. unfold address. cbn [width].
 set (piece:=candidate d m raw).
 assert (N:piece<>[]) by (unfold piece,candidate;now destruct d,m).
 pose proof (@translate_and_replace [] before piece saved N) as T.
 exact T.
Qed.
Print Assumptions exact_emission.
Print Assumptions receipt_owner.
Print Assumptions exact_cut.
