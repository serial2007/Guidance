(* Discharge the boundary hypothesis on a class of destinations.
   A quoted title may contain parentheses or escaped quotes. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender SourceLex SourceMarkup LocationLoop DelimiterLocation
 ImageSpelling.

Definition pathChar c := white c=false /\ Nat.eqb c 60=false /\
 Nat.eqb c 34=false /\ Nat.eqb c 39=false /\ Nat.eqb c 40=false /\
 Nat.eqb c 41=false /\ Nat.eqb c 92=false.
Fixpoint barePath s :=
 match s with []=>True | c::rest=>pathChar c /\ barePath rest end.
Lemma back_acc s : forall acc,backwards s acc=reverseText s++acc.
Proof.
 induction s as [|x xs IH];intro acc;[reflexivity|].
 change (backwards xs (x::acc)=backwards xs [x]++acc).
 rewrite (IH (x::acc)),(IH [x]),<-app_assoc. reflexivity.
Qed.
Lemma back_join a b : reverseText (a++b)=reverseText b++reverseText a.
Proof.
 unfold reverseText. revert b. induction a as [|x xs IH];intro b.
 - cbn [app backwards]. now rewrite ScopeBoundaries.append_nil.
 - cbn [app backwards]. rewrite (back_acc (xs++b) [x]),(back_acc xs [x]).
   change (reverseText (xs++b)++[x]=reverseText b++reverseText xs++[x]).
   unfold reverseText. now rewrite IH,app_assoc.
Qed.
Lemma back_twice a : reverseText (reverseText a)=a.
Proof.
 induction a as [|x t IH];[reflexivity|].
 change (reverseText (backwards t [x])=x::t).
 now rewrite back_acc,back_join,IH.
Qed.
Lemma back_path s : barePath s -> forall acc,barePath acc -> barePath (backwards s acc).
Proof.
 induction s as [|x xs IH];intros H a A;[exact A|].
 destruct H. apply IH;[assumption|now split].
Qed.
Lemma untrimmed s : barePath s -> leftTrim s=s.
Proof.
 destruct s as [|c t];[reflexivity|].
 intros [[W _] _]. unfold leftTrim. cbn [dropWhile]. now rewrite W.
Qed.
Lemma path_trim s : barePath s -> trim s=s.
Proof.
 intro H. unfold trim. rewrite (untrimmed s H),untrimmed;[apply back_twice|].
 apply back_path;[assumption|exact I].
Qed.
Lemma skip_path s t : barePath s ->
 dropWhile (fun x=>negb (white x)) (s++t)=dropWhile (fun x=>negb (white x)) t.
Proof.
 induction s as [|c s IH];[reflexivity|].
 intros [[W _] T]. cbn [app dropWhile]. rewrite W. now apply IH.
Qed.

Lemma path_step c st : pathChar c -> exposed st ->
 barrier Target st c=false /\ readUnit Target st c=Some (state 0 0 false false c).
Proof.
 intros [W [A [B [C [D [E F]]]]]] [I [J K]].
 assert (LF:Nat.eqb c 10=false).
 { destruct (Nat.eqb c 10) eqn:H;[apply eqb_true in H;subst;discriminate|reflexivity]. }
 split;[unfold barrier;now rewrite LF|].
 unfold readUnit,protected. rewrite I,J,K.
 change (closer Target) with 41. change (opener Target) with 40.
 rewrite A,B,C,D,E,F. now destruct (orb (initial st) (white (previous st))).
Qed.
Lemma path_scan s : barePath s -> forall st,exposed st ->
 exists final,Prefix Target st s final /\ exposed final.
Proof.
 induction s as [|c s IH];intros H st E.
 - exists st. split;[constructor|assumption].
 - destruct H as [C T]. destruct (path_step _ _ C E) as [B A].
   destruct (IH T (state 0 0 false false c)) as [f [F G]];[repeat split|].
   exists f. split;[eapply More;[exact B|exact A|exact F]|exact G].
Qed.
Open Scope md_scope.
Definition afterPath (s:Text) := match s with
 | 60::xs=>match findText ">" xs with Some k=>skipn (S k) xs | _=>s end
 | _=>dropWhile (fun x=>negb (white x)) s end.
Lemma non_angle c t : Nat.eqb c 60=false ->
 afterPath (c::t)=dropWhile (fun x=>negb (white x)) (c::t).
Proof. do 61 (destruct c;[intro;try discriminate;reflexivity|]). reflexivity. Qed.
Lemma path_only s : barePath s -> destination s.
Proof.
 intro H. split;[apply path_scan;[exact H|repeat split]|].
 unfold linkParts. rewrite (path_trim s H).
 pose proof (skip_path s [] H) as T. rewrite ScopeBoundaries.append_nil in T.
 assert (K:afterPath s=[]).
 { destruct s as [|c s];[reflexivity|]. destruct H as [[_ [A _]] _].
   now rewrite non_angle by assumption. }
 fold (afterPath s). now rewrite K.
Qed.

(* Quoted data is a stream of safe characters and backslash pairs.
   Only an unescaped double quote can leave this lexical state. *)
Inductive Title : Text -> Prop :=
| EmptyTitle : Title []
| UnitTitle c t : Nat.eqb c 10=false -> Nat.eqb c 34=false -> Nat.eqb c 92=false ->
   Title t -> Title (c::t)
| QuotedTitle c t : Nat.eqb c 10=false -> Title t -> Title (92::c::t).
Definition tailTitle t := 32::34::t++[34].
Lemma stay_quoted title : Title title -> forall last,
 Prefix Target (state 0 34 false false last) (title++[34]) (state 0 0 false false 34).
Proof.
 intro H. induction H as [|c t L Q B T IH|c t L T IH];intro last.
 - eapply More;[reflexivity|reflexivity|constructor].
 - eapply More;[unfold barrier;now rewrite L| |exact (IH c)].
   unfold readUnit. cbn [escaped isTag negb quote depth].
   now rewrite B,Q.
 - eapply More;[reflexivity|reflexivity|].
   eapply More;[unfold barrier;now rewrite L|reflexivity|exact (IH c)].
Qed.
Lemma with_title path title : barePath path -> Title title ->
 forall st,exposed st ->
 Prefix Target st (path++tailTitle title) (state 0 0 false false 34).
Proof.
 intros P T. induction path as [|c path IH];intros st U.
 - destruct U as [A [B C]]. eapply More;[reflexivity| |].
   + unfold readUnit,protected. rewrite A,B,C.
     destruct (orb (initial st) (white (previous st)));reflexivity.
   + eapply More;[reflexivity|reflexivity|]. now apply stay_quoted.
 - destruct P as [H K]. destruct (path_step _ _ H U) as [B A].
   eapply More;[exact B|exact A|apply IH;[exact K|repeat split]].
Qed.
Lemma keep_quoted x l : white x=false ->
 trim (x::l++[34])=x::l++[34].
Proof.
 intro H. unfold trim,leftTrim.
 change (dropWhile white (x::l++[34])) with (if white x then dropWhile white (l++[34]) else x::l++[34]).
 rewrite H. change (reverseText (dropWhile white (reverseText ((x::l)++[34])))=(x::l)++[34]).
 rewrite back_join. change (reverseText (34::reverseText (x::l))=(x::l)++[34]).
 change (reverseText (reverseText [34]++reverseText (x::l))=(x::l)++[34]). rewrite <-back_join. apply back_twice.
Qed.
Theorem path_title c rest title : barePath (c::rest) -> Title title ->
 destination ((c::rest)++tailTitle title).
Proof.
 intros P T. split.
 - exists (state 0 0 false false 34). split;[apply with_title;try assumption|];repeat split.
 - destruct P as [[W [A B]] P]. unfold linkParts.
   assert (E:trim ((c::rest)++tailTitle title)=(c::rest)++tailTitle title).
   { unfold tailTitle. change (trim (c::rest++(32::34::title)++[34])=c::rest++(32::34::title)++[34]).
     rewrite app_assoc. now apply keep_quoted. }
   rewrite E. fold (afterPath ((c::rest)++tailTitle title)).
   change (afterPath ((c::rest)++tailTitle title)) with (afterPath (c::rest++tailTitle title)).
   rewrite non_angle by assumption.
   pose proof (skip_path (c::rest) (tailTitle title) (conj (conj W (conj A B)) P)) as K.
   cbn [app] in K. rewrite K.
   change (dropWhile (fun x=>negb (white x)) (tailTitle title)) with (tailTitle title).
   assert (U:trim (tailTitle title)=34::title++[34]).
   { change (trim (tailTitle title)) with (trim (34::title++[34])). now apply keep_quoted. }
   rewrite U. rewrite back_join. reflexivity.
Qed.
Print Assumptions path_only.
Print Assumptions path_title.

(* The path here is the already escaped destination, prior to appending
   the title. In the title each backslash and quote consumes its peer.
   The pre-escaped text has no physical LF after linkTarget's LF pass. *)
Fixpoint quoteTitle s :=
 match s with
 | []=>[]
 | c::t=>if orb (Nat.eqb c 92) (Nat.eqb c 34)
         then 92::c::quoteTitle t else c::quoteTitle t end.
Fixpoint singleLine s :=
 match s with []=>True | c::t=>Nat.eqb c 10=false /\ singleLine t end.
Lemma title_stream s : singleLine s -> Title (quoteTitle s).
Proof.
 induction s as [|c s IH];intro H;[constructor|].
 destruct H as [A B]. cbn [quoteTitle]. specialize (IH B).
 destruct (Nat.eqb c 92) eqn:X,(Nat.eqb c 34) eqn:Y;
   [apply QuotedTitle|apply QuotedTitle|apply QuotedTitle|apply UnitTitle];assumption.
Qed.
Definition linkBody path title :=
 match title with []=>path | _=>path++tailTitle (quoteTitle title) end.
Theorem assembled_target c path title :
 barePath (c::path) -> singleLine title -> destination (linkBody (c::path) title).
Proof.
 intros P L. destruct title;[now apply path_only|].
 apply path_title;[exact P|now apply title_stream].
Qed.

Require Import ImageLabelProgram ObjectBinding RecoveryPath RecoveryTotal.
Theorem asset_label_round_trip c path title text pure cell axes width height refs rest :
 barePath (c::path) -> singleLine title ->
 let target:=linkBody (c::path) title in
 let w:=widthFor (negb pure) axes width in let h:=heightFor axes w height in
 exists label decodedPath decodedTitle,
 let wire:=imageWire label target in
 let step:=readLink refs true (label++93::40::target++41::rest) in
 printAlt text cell pure axes width height=Some label /\
 SourceMarkup.width step=length wire /\
 identityOf (tokenAt wire (op step))=
  Some (key false decodedPath text decodedTitle false (placement w h [] [])).
Proof.
 intros P L target w h.
 pose proof (assembled_target c path title P L) as D.
 destruct (ImageNumber.emitted_axes cell (negb pure) axes width height) as [sz [V [Y G]]].
 set (label:=writeAlt text (ImageLabel.metadata cell sz)).
 assert (K:plainLabel label) by (apply safe_join;[apply safe_text|now apply safe_meta]).
 destruct (ImageLabel.image_key text cell sz (trim target) (imageWire label target) V)
   as [dest [caption E]].
 exists label,dest,caption. cbn zeta. rewrite read_wire by assumption.
 split;[unfold printAlt;now rewrite Y|]. split;[reflexivity|].
 rewrite G in E. exact E.
Qed.
Print Assumptions asset_label_round_trip.
