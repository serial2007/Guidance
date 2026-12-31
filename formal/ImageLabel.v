From Corelib Require Import Lists.ListDef.
Require Import EditRender NativeEdit LinkLabel SourceMarkup AuthoringProgram ImageLabelProgram ImageAtom.

(* The fuel is determined by the serialized input. No size, cut position,
   or decoded label is supplied to the reader. *)
Lemma prefix_events text post suffix :
 (forall k,length suffix<=k -> imageEvents k suffix=post) ->
 forall fuel,length (writeAlt text suffix)<=fuel ->
 imageEvents fuel (writeAlt text suffix)=map emitted text++post.
Proof.
 unfold writeAlt. intro P. induction text as [|c t IH];intros fuel H;[apply P,H|].
 cbn [writeLabel] in *. rewrite <-app_assoc in H |- *.
 destruct (atom_head c) as [h [tail [L _]]].
 pose proof (proj1 (atomic c (writeLabel t++suffix))) as A.
 rewrite L in A,H |- *. destruct fuel as [|k];[inversion H|].
 cbn [app imageEvents] in A |- *. rewrite A,IH;[reflexivity|].
 apply le_S_n in H. clear -H.
 induction tail as [|a rest J];[exact H|].
 apply J. exact (le_S_n _ _ (le_S _ _ H)).
Qed.

Lemma payload text rest : values (map emitted text++rest)=text++values rest.
Proof.
 unfold values. induction text as [|c t IH];[reflexivity|].
 cbn [map app]. now rewrite (proj1 (proj2 (atomic c []))),IH.
Qed.
Lemma after_text text rest : forall i,
 scan (map emitted text++rest) i None=scan rest (length text+i) None.
Proof.
 induction text as [|c t IH];intro i;[reflexivity|].
 pose proof (proj2 (proj2 (atomic c []))) as A.
 cbn [map app length]. change (S (length t)+i) with (S (length t+i)). rewrite plus_n_Sm.
 destruct (emitted c) as [[|] u];[|apply IH].
 cbn [scan] in A |- *. destruct (delimiter u);[discriminate|apply IH].
Qed.

Theorem no_false_dimensions text : imageParts (writeAlt text [])=(text,None).
Proof.
 unfold imageParts. rewrite (prefix_events text []);[|intros [|k] H;reflexivity|apply le_n].
 unfold finish. rewrite payload,after_text. cbn [scan values map].
 rewrite ScopeBoundaries.append_nil. reflexivity.
Qed.

Fixpoint raw s :=
 match s with []=>True | c::t=>Nat.eqb c 38=false /\ delimiter c=false /\ raw t end.
Lemma raw_tail s : raw s -> forall n, length s<=n -> imageEvents n s=map plain s.
Proof.
 induction s as [|c t IH];intros H [|n] B;try reflexivity;[inversion B|].
 destruct H as [A [_ T]]. cbn [imageEvents]. unfold imageUnit.
 rewrite A,IH;[reflexivity|assumption|exact (le_S_n _ _ B)].
Qed.
Lemma raw_scan s : raw s -> forall i prior, scan (map plain s) i prior=prior.
Proof.
 induction s as [|c t IH];intros H i p;[reflexivity|].
 destruct H as [_ [D T]]. cbn [scan map plain]. rewrite D. now apply IH.
Qed.
Lemma only_size c tail text sizes :
 delimiter c=true -> Nat.eqb c 38=false -> raw tail ->
 dimensions (c::tail)=Some sizes ->
 imageParts (writeAlt text (c::tail))=(text,Some sizes).
Proof.
 intros D A R Z. unfold imageParts.
 rewrite (prefix_events text (map plain (c::tail)));[| |apply le_n].
 - unfold finish. rewrite payload,after_text,<-plus_n_O.
   cbn [scan plain map]. rewrite D,raw_scan by assumption.
   assert (V:forall s,values (map plain s)=s).
   { unfold values. induction s;[reflexivity|]. cbn [map plain snd]. now rewrite IHs. }
   change (plain c::map plain tail) with (map plain (c::tail)).
   now rewrite V,drop_prefix,Z,keep_prefix.
 - intros [|n] H;[inversion H|]. cbn [imageEvents]. unfold imageUnit.
   rewrite A,raw_tail;[reflexivity|assumption|exact (le_S_n _ _ H)].
Qed.

Fixpoint digits s :=
 match s with []=>True | c::t=>ImageLabelProgram.digit c=true /\ digits t end.
Definition field s := validWidth (length s)=true /\ digits s.
Lemma digit_facts c : ImageLabelProgram.digit c=true ->
 Nat.eqb c 38=false /\ delimiter c=false /\ Nat.eqb c 120=false.
Proof.
 do 58 (destruct c as [|c];[intro H;try discriminate;repeat split|]).
 discriminate.
Qed.
Lemma raw_digits s tail : digits s -> raw tail -> raw (s++tail).
Proof.
 induction s as [|c s IH];intros D H;[exact H|].
 destruct D as [D T]. destruct (digit_facts _ D) as [A [B _]].
 split;[exact A|]. split;[exact B|auto].
Qed.
Lemma positive s : field s -> Nat.eqb (number s) 0=false.
Proof.
 intros [W D]. unfold number. rewrite W. generalize 0 at 1.
 clear W. induction s as [|c t IH];intro acc.
 - cbn [ImageLabelProgram.decimal]. unfold bounded.
   destruct (Nat.eqb acc 0) eqn:E;[reflexivity|].
   destruct (Nat.ltb 8192 acc);[reflexivity|exact E].
 - destruct D as [A B]. cbn [ImageLabelProgram.decimal]. rewrite A. auto.
Qed.

Definition afterWidth (h:Text) := match h with []=>[] | _=>120::h end.
Definition heightOf (h:Text) := match h with []=>None | _=>Some h end.
Lemma split_width w h : digits w ->
 aroundX (w++afterWidth h)=(w,heightOf h).
Proof.
 induction w as [|c t IH];intro D;[now destruct h|].
 destruct D as [A B]. specialize (IH B).
 cbn [app]. do 58 (destruct c as [|c];[try discriminate;cbn [aroundX];now rewrite IH|]).
 discriminate.
Qed.
Lemma suffix_decodes cell w h : field w -> (h=[] \/ field h) ->
 dimensions (sized cell w h)=Some (w,h).
Proof.
 intros W H. pose proof (split_width w h (proj2 W)) as X.
 unfold afterWidth in X. unfold sized. destruct cell;cbn [header app dimensions];
 rewrite X,(positive _ W);destruct H as [H|H].
 - now subst h.
 - destruct h;[reflexivity|]. cbn [heightOf]. now rewrite (positive _ H).
 - now subst h.
 - destruct h;[reflexivity|]. cbn [heightOf]. now rewrite (positive _ H).
Qed.

Theorem sized_round_trip text cell w h :
 field w -> (h=[] \/ field h) ->
 imageParts (writeAlt text (sized cell w h))=(text,Some (w,h)).
Proof.
 intros W H. pose proof (suffix_decodes cell w h W H) as Z.
 assert (R:raw (w++afterWidth h)).
 { apply raw_digits;[exact (proj2 W)|]. destruct H as [H|H];[subst;exact I|].
   destruct h as [|d h];[exact I|].
   cbn [afterWidth]. split;[reflexivity|]. split;[reflexivity|].
   rewrite <-ScopeBoundaries.append_nil. apply raw_digits;[exact (proj2 H)|exact I]. }
 unfold afterWidth in R. destruct cell;apply only_size;try reflexivity;try exact Z.
 - do 5 (split;[reflexivity|];split;[reflexivity|]). exact R.
 - exact R.
Qed.

Theorem image_label_round_trip text cell sizes :
 (match sizes with None=>True | Some (w,h)=>field w /\ (h=[] \/ field h) end) ->
 let suffix:=match sizes with None=>[] | Some (w,h)=>sized cell w h end in
 imageParts (writeAlt text suffix)=(text,sizes).
Proof.
 destruct sizes as [[w h]|];[intros [W H];now apply sized_round_trip|].
 intro. apply no_false_dimensions.
Qed.
Print Assumptions image_label_round_trip.

Require Import SourceLex ObjectBinding RecoveryPath RecoveryTotal.
Definition validSizes (sizes:option (Text*Text)) :=
 match sizes with None=>True | Some (w,h)=>field w /\ (h=[] \/ field h) end.
Definition metadata cell (sizes:option (Text*Text)) :=
 match sizes with None=>[] | Some (w,h)=>sized cell w h end.
Definition geometry (sizes:option (Text*Text)) :=
 match sizes with
 | None=>noPlacement
 | Some (w,h)=>placement (number w) (number h) [] [] end.

(* This removes the label and size observations from the hypotheses
   of object_at_iff. Destination and title still use the lexical view;
   decoding URL attributes and rotation is a separate obligation. *)
Theorem image_key text cell sizes target bytes :
 validSizes sizes ->
 exists path caption,
 identityOf (tokenAt bytes (imageToken target (writeAlt text (metadata cell sizes))))=
 Some (key false path text caption false (geometry sizes)).
Proof.
 intro H. unfold imageToken.
 assert (E:imageParts (writeAlt text (metadata cell sizes))=(text,sizes))
   by exact (image_label_round_trip text cell sizes H).
 rewrite E.
 destruct (splitTarget target) as [url [|c rest]];destruct sizes as [[w h]|];
   eexists;eexists;reflexivity.
Qed.

Theorem image_ownership text cell sizes target bytes pre post :
 validSizes sizes ->
 let t:=tokenAt bytes (imageToken target (writeAlt text (metadata cell sizes))) in
 let slots:=entries (pre++t::post) 0 in
 exists path caption, forall observed a,
 RecoveryTotal.nth (project slots observed) (ordinal pre)=Some (Some a) <->
 length slots=length observed /\
 RecoveryTotal.nth observed (ordinal pre)=
    Some (Some (key false path text caption false (geometry sizes))) /\ a=OccurrenceClosure.rawSize pre.
Proof.
 intros H t slots.
 destruct (image_key text cell sizes target bytes H) as [path [caption I]].
 exists path,caption. intros observed a.
 apply (@object_at_iff (pre++t::post) pre t post _ observed a eq_refl I).
Qed.
Print Assumptions image_ownership.
