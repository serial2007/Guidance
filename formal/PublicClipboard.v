(* Provenance of public characters. Do not scan and delete a substring
   that looks like private data: an author can type that very substring.
   Verify that all added text belongs to a closed syntax alphabet and
   that the storage spelling cannot affect any public channel. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Selection Operations StringEditor Rendering Rank Balance Bridge
 Restriction NativeEdit ScopeBoundaries SourceLex SourceMarkup MathProgram MathScope
 FormulaWriterProgram FormulaLocation FenceLexer PublicProgram.
Require PublicKernel FenceLookup.

Definition syntax c:=c=9 \/ c=10 \/ c=32 \/ c=33 \/ c=34 \/ c=35 \/ c=36 \/
 c=40 \/ c=41 \/ c=42 \/ c=43 \/ c=45 \/ c=46 \/ c=58 \/ c=60 \/ c=62 \/
 c=91 \/ c=92 \/ c=93 \/ c=95 \/ c=96 \/ c=124 \/ c=126.
Inductive projects:Text->Text->Prop :=
 | copy (s:Text):projects s s
 | mark c:syntax c->projects [] [c]
 | beside a b x y:projects a x->projects b y->projects (a++b) (x++y).
Lemma mark_l c a b:syntax c->projects a b->projects a (c::b).
Proof. intros K P. exact (beside [] a [c] b (mark _ K) P). Qed.
Lemma fixed_literal c:projects [c] (symbol c).
Proof. unfold symbol. destruct (PublicKernel.escape c);[apply mark_l;[unfold syntax;intuition|]|];constructor. Qed.
Theorem ordinary s:projects s (literal s).
Proof.
 induction s as [|c t IH];[constructor|].
 exact (beside [c] t _ _ (fixed_literal c) IH).
Qed.
Fixpoint unquote (s:Text):Text :=
 match s with []=>[] | 92::x::t=>x::unquote t | c::t=>c::unquote t end.
Lemma one c t:unquote (symbol c++t)=c::unquote t.
Proof.
 unfold symbol. destruct (PublicKernel.escape c) eqn:E;[reflexivity|].
 do 93 (destruct c;[try discriminate;reflexivity|]). reflexivity.
Qed.
Theorem text_roundtrip s:unquote (literal s)=s.
Proof. unfold literal. induction s;[reflexivity|]. cbn [flat_map]. now rewrite one,IHs. Qed.

Lemma fences m d : projects [] (beginToken d m) /\ projects [] (endToken d m).
Proof.
 destruct m,d;split;cbn [beginToken endToken];
 repeat (apply mark_l;[unfold syntax;intuition|]);constructor.
Qed.
Theorem raw_tex s m :
 projects s (formula m s) /\
 (formula m s=s \/ exists d,formula m s=candidate d m s /\
   (forall tail,First d m (s++endToken d m++tail) (length s))).
Proof.
 unfold formula,PublicProgram.choice,PublicKernel.formula.
 destruct (andb _ _) eqn:D.
 - destruct (fences m true) as [L R]. split.
   + pose proof (beside [] (s++[]) _ _ L (beside s [] _ _ (copy s) R)) as H.
     rewrite append_nil in H. exact H.
   + right. exists true. split;[reflexivity|]. intro t. apply exact_end.
     destruct (atEnd true m s);[reflexivity|discriminate].
 - destruct (atEnd false m s) eqn:A.
   + destruct (fences m false) as [L R]. split.
     * pose proof (beside [] (s++[]) _ _ L (beside s [] _ _ (copy s) R)) as H.
       rewrite append_nil in H. exact H.
     * right. exists false. split;[reflexivity|]. intro t. now apply exact_end.
   + split;[constructor|now left].
Qed.
Lemma width_monotone s :forall k w,w<=measure s k w.
Proof.
 induction s;intros k w;[apply le_n|]. cbn [measure].
 eapply trans;[|apply IHs]. apply FenceLookup.max_l.
Qed.
Lemma prefix_bound s:forall k w,k<w -> k+equalRun 96 s<measure s k w.
Proof.
 induction s as [|x t IH];intros k w K;[now rewrite <-plus_n_O|].
 cbn [measure equalRun]. assert (E:Nat.eqb x 96=Nat.eqb 96 x).
 { destruct (Nat.eqb x 96) eqn:A,(Nat.eqb 96 x) eqn:B;try reflexivity;
    [apply eqb_true in A|apply eqb_true in B];subst;discriminate. }
 rewrite E. destruct (Nat.eqb 96 x).
 - rewrite <-plus_n_Sm. replace (S (k+equalRun 96 t)) with ((k+1)+equalRun 96 t) by now rewrite <-plus_n_Sm,<-plus_n_O.
   apply IH. unfold lt. eapply trans;[|apply FenceLookup.max_r]. rewrite <-!plus_n_Sm,<-!plus_n_O. apply le_n.
 - rewrite <-plus_n_O. exact (trans K (trans (FenceLookup.max_l _ _) (width_monotone t _ _))).
Qed.
Theorem fence_wider pre post: equalRun 96 post<measure (pre++post) 0 1.
Proof.
 assert (G:forall p k w,k<w ->equalRun 96 post<measure (p++post) k w).
 { induction p as [|x p IH];intros k w K.
   - eapply trans;[|exact (prefix_bound post k w K)]. apply le_n_S.
     rewrite comm. apply plus_left.
   - cbn [app measure]. apply IH. unfold lt. eapply trans;[|apply FenceLookup.max_r]. rewrite <-!plus_n_Sm,<-!plus_n_O. apply le_n. }
 apply G,le_n.
Qed.
Lemma repeated c n:syntax c->projects [] (copies n c).
Proof. intro S. induction n;[constructor|]. apply mark_l;assumption. Qed.
Theorem raw_code s:
 projects s (code s) /\
 (s=[] \/ exists l r,code s=l++s++r /\ selected (code s) (length l) (length s)=s).
Proof.
 unfold code. cbn zeta. destruct (isEmpty s) eqn:E.
 - destruct s;[split;[constructor|now left]|discriminate].
 - pose proof (repeated 96 (measure s 0 1) ltac:(unfold syntax;intuition)) as L.
   set (f:=copies (measure s 0 1) 96) in *.
   destruct (padding s).
   + assert (H:projects [] [32]) by (apply mark;unfold syntax;intuition).
     pose proof (beside [] (s++[]) (f++[32]) (s++32::f)
       (beside [] [] _ _ L H) (beside s [] _ _ (copy s) (beside [] [] _ _ H L))) as P.
     rewrite append_nil in P. replace (f++(32::s++[32])++f) with ((f++[32])++s++32::f)
       by (rewrite <-!app_assoc;cbn [app];now rewrite <-app_assoc).
     split;[exact P|]. right. exists (f++[32]),(32::f). split;[reflexivity|apply copy_exact].
   + pose proof (beside [] (s++[]) _ _ L (beside s [] _ _ (copy s) L)) as P.
     rewrite append_nil in P. split;[exact P|]. right. exists f,f. split;[reflexivity|apply copy_exact].
Qed.

(* Neither HTML entities nor storage keywords may be generated as text.
   Keep even their exact order and multiplicity in *authored* input. *)
Definition authoredUnit c :=
 orb (Nat.eqb c 38) (orb (Nat.eqb c 59) (andb (Nat.leb 97 c) (Nat.leb c 122))).
Fixpoint observe (s:Text):Text:=match s with []=>[]
 | c::t=>if authoredUnit c then c::observe t else observe t end.
Lemma observe_app a b:observe (a++b)=observe a++observe b.
Proof. induction a;[reflexivity|]. cbn [app observe]. rewrite IHa. now destruct (authoredUnit _). Qed.
Lemma visible s wire:projects s wire -> observe wire=observe s.
Proof.
 intro H. induction H as [|c M|l r a b A L B R];[reflexivity| |now rewrite !observe_app,L,R].
 unfold syntax in M. repeat destruct M as [M|M];subst;reflexivity.
Qed.
Lemma escaped_bytes enc s :
 (forall c,observe (enc c)=observe [c]) ->
 observe (flat_map enc s)=observe s.
Proof.
 intro E. induction s as [|x t IH];[reflexivity|].
 cbn [flat_map]. rewrite observe_app,E,IH,<-observe_app. reflexivity.
Qed.
Lemma url_exact s :observe (url s)=observe s.
Proof.
 unfold url. assert (A:observe (flat_map uriByte s)=observe s).
 { apply escaped_bytes. intro c. do 63 (destruct c;[reflexivity|]). reflexivity. }
 destruct (orb _ _);[|exact A]. change (observe (flat_map uriByte s++[62])=observe s).
 rewrite observe_app,A. apply append_nil.
Qed.
Lemma caption_exact s:observe (tooltip s)=observe s.
Proof.
 assert (A:observe (flat_map titleByte s)=observe s).
 { apply escaped_bytes. intro c. unfold titleByte. now destruct (orb _ _). }
 destruct s as [|c t];[reflexivity|]. change (observe (flat_map titleByte (c::t)++[34])=observe (c::t)).
 rewrite observe_app,A. apply append_nil.
Qed.
Lemma link_exact label href title:
 observe (link label href title)=observe label++observe href++observe title.
Proof.
 unfold link. change (observe (label++93::40::url href++tooltip title++[41])=observe label++observe href++observe title).
 rewrite observe_app. f_equal.
 change (observe (url href++tooltip title++[41])=observe href++observe title).
 rewrite !observe_app,url_exact,caption_exact. f_equal. apply append_nil.
Qed.
Lemma repeat_exact n a b:observe a=observe b -> observe (repeat a n)=observe (repeat b n).
Proof.
 intro H. induction n;[reflexivity|]. cbn [repeat]. now rewrite !observe_app,H,IHn.
Qed.
Definition units image eq s path alt caption count :=
 if image:bool then if eq:bool then repeat s count else repeat (alt++path++caption) count
 else s.
Theorem all_runs image eq mono display s path alt caption count:
 observe (emit image eq mono display s path alt caption count)=
 observe (units image eq s path alt caption count).
Proof.
 unfold emit,units,PublicKernel.classify.
 destruct image.
 - destruct eq;apply repeat_exact.
   + apply visible,raw_tex.
   + unfold label. change (observe (link (literal alt) path caption)=observe (alt++path++caption)).
     now rewrite link_exact,!observe_app,(visible _ _ (ordinary alt)).
 - destruct mono;apply visible;[apply raw_code|apply ordinary].
Qed.
Inductive Content :=
 | Authored (s:Text)
 | Run (image tex fixed display:bool) (s href alt title:Text) (n:nat)
 | WrapLink (inner:Content) (href title:Text)
 | Joined (l r:Content)
 | Punctuation (c:nat) (proof:syntax c).
Fixpoint sourceUnits f:Text:=match f with
 | Authored s=>s
 | Run i e m d s path alt t n=>units i e s path alt t n
 | WrapLink child href title=>sourceUnits child++href++title
 | Joined l r=>sourceUnits l++sourceUnits r
 | Punctuation _ _=>[] end.
Fixpoint output f:Text:=match f with
 | Authored s=>s
 | Run i e m d s path alt t n=>emit i e m d s path alt t n
 | WrapLink child href title=>link (output child) href title
 | Joined l r=>output l++output r
 | Punctuation c _=>[c] end.
Theorem whole_selection f :
 observe (output f)=observe (sourceUnits f).
Proof.
 induction f;cbn [output sourceUnits];[reflexivity|apply all_runs| | |].
 - now rewrite link_exact,!observe_app,IHf.
 - now rewrite !observe_app,IHf1,IHf2.
 - exact (visible _ _ (mark _ proof)).
Qed.
Definition external flavor:=match flavor with PrivateMarkdown|PrivateRich=>False|_=>True end.
Theorem channel_separation flavor p md html file source rich otherSource otherRich :
 external flavor ->
 offer p md html file source rich flavor=offer p md html file otherSource otherRich flavor.
Proof. destruct flavor;try contradiction;reflexivity. Qed.
Print Assumptions raw_tex.
Print Assumptions fence_wider.
Print Assumptions text_roundtrip.
Print Assumptions whole_selection.
Print Assumptions channel_separation.

(* A selected range may cover just one occurrence in a longer Qt fragment.
   Source length never controls the number of emitted formulas or alt texts. *)
Lemma upper a b:a<=b -> Nat.min a b=a.
Proof. revert b. induction a;intros [|b] L;try reflexivity;[inversion L|]. cbn. now rewrite IHa by now apply le_S_n. Qed.
Lemma clip_exact pre span post pos:
 clipped (pre++span++post) pos (pos+length pre) (pos+length pre+length span)=span.
Proof.
 unfold clipped.
 rewrite Balance.max_reverse by apply plus_left.
 rewrite upper by (rewrite !length_app,!assoc;apply plus_left).
 rewrite !sub_plus. destruct (Nat.ltb _ _) eqn:H.
 - apply copy_exact.
 - destruct span;[reflexivity|]. exfalso.
   assert (K:Nat.ltb (pos+length pre) (pos+length pre+length (n::span))=true).
   { apply le_bool. cbn [length]. rewrite <-plus_n_Sm. apply le_n_S,plus_left. }
   congruence.
Qed.
Lemma repeated_data l r n:projects l r -> projects (repeat l n) (repeat r n).
Proof. intro P. induction n;[constructor|apply beside;assumption]. Qed.
Theorem plain_projection image eq mode src alt pre pick post pos:
 let raw:=pre++pick++post in
 let exposed:=plain eq image mode src alt raw pos (pos+length pre) (pos+length pre+length pick) in
 projects (if eq:bool then repeat src (length pick)
           else if image:bool then repeat alt (length pick) else pick) exposed.
Proof.
 cbn zeta. unfold plain. rewrite clip_exact. destruct eq;[apply repeated_data,raw_tex|].
 destruct image;constructor.
Qed.
Theorem grid_plain selected_ column:
 projects [] (PublicProgram.boundary selected_ column).
Proof. destruct selected_,column;cbn [PublicProgram.boundary];try apply copy;apply mark;unfold syntax;intuition. Qed.
Theorem private_never_reparsed m s:
 emit true true false m s [] [] [] 1=formula m s /\
 projects s (emit true true false m s [] [] [] 1).
Proof.
 change (formula m s++[]=formula m s /\ projects s (formula m s++[])).
 rewrite append_nil. split;[reflexivity|apply raw_tex].
Qed.
Print Assumptions plain_projection.
Print Assumptions grid_plain.
Print Assumptions private_never_reparsed.
