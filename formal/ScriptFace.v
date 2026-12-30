(* Positive refinement of the script font helpers. A code unit is not
   a grapheme. Pairing never crosses a requested endpoint. Qt strings,
   property access, value copies and appends use their value semantics.
   The trace of a visitor does not interpret arbitrary callback effects. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor Native NativeEdit
  Selection Restriction Rank Balance Reload NativeEntries UnifiedEdit ScriptFaceProgram.
Set Implicit Arguments.

(* A local queue and the English override inherit independently. There
   is an important asymmetry: Some [] disables the English override,
   whereas an empty local primary queue uses the default queue. *)
Definition wantedFonts d s :=
  fonts (match localQueue s with Some (x::xs) => x::xs | _ => primaryNames d end)
        (match localEnglish s with Some e => e | None => englishName d end).
Definition wantedNames d (side:bool) :=
  match side,englishName d with
  | true,(x::xs) => [x::xs]
  | _,_ => primaryNames d
  end.
Definition hasLocal s :=
  match localQueue s,localEnglish s with None,None=>false | _,_=>true end.
Definition configurable f :=
  match hasLocal (authored f),familyProperty f,automaticFamily f with
  | false,Some _,Some true=>true
  | false,Some _,_=>false
  | _,_,_=>true
  end.
Definition usable s :=
  match imageFormat s,fixedPitch s,objectKind s with
  | false,false,NoObject | false,false,TableCellObject | false,false,TableObject=>true
  | _,_,_=>false
  end.
Definition wantedFace d f western :=
  if configurable f then
    let q:=wantedNames d western in
    charFormat (authored f) (match q with []=>None | _=>Some q end)
               (if hasLocal (authored f) then None else Some true)
  else f.
Definition targetFace d f western :=
  if usable (authored f) then wantedFace (wantedFonts d (authored f)) f western else f.

Theorem override_exact (a:Args F_ScriptFonts_usesEnglish) :
  let '(w,(e,_)):=a in usesEnglish w e=true <-> w=true /\ e=true.
Proof. destruct a as [w [e []]]. destruct w,e; simpl; intuition discriminate. Qed.
Theorem families_exact d w : families d w=wantedNames d w.
Proof. destruct d as [p [|x xs]],w; reflexivity. Qed.
Theorem inherited d f : forFormat d f=wantedFonts d (authored f).
Proof.
  destruct d as [p e],f as [[[[|n ns]|] [x|] k i t rest] physical auto]; reflexivity.
Qed.
Lemma local_exact f : hasQueue f=hasLocal (authored f).
Proof. unfold hasQueue,hasLocal. destruct (localQueue _),(localEnglish _);reflexivity. Qed.
Lemma protected_exact f :
  andb (negb (hasQueue f)) (negb (usesFallback f))=negb (configurable f).
Proof.
  unfold usesFallback,configurable. rewrite local_exact.
  destruct (hasLocal _),(familyProperty f),(automaticFamily f) as [[|]|];reflexivity.
Qed.
Lemma script_eligible f : supportsScript f=usable (authored f).
Proof. destruct f as [[q e [] [] [] rest] p a];reflexivity. Qed.
Theorem applied d f w : applyFace d f w=wantedFace d f w.
Proof.
  unfold applyFace,wantedFace. rewrite protected_exact, families_exact.
  destruct (configurable f); [|reflexivity].
  rewrite local_exact. destruct (wantedNames d w); reflexivity.
Qed.
Theorem all_logical_fields d f w : authored (applyFace d f w)=authored f.
Proof. rewrite applied. unfold wantedFace. destruct (configurable f); reflexivity. Qed.
Lemma remains_configurable d f w :
  configurable (applyFace d f w)=configurable f.
Proof.
  rewrite applied. unfold wantedFace. destruct (configurable f) eqn:E; [|exact E].
  unfold configurable. cbn [authored familyProperty automaticFamily].
  destruct (hasLocal (authored f)),(wantedNames d w);reflexivity.
Qed.
(* The previous physical display choice never feeds into the next
   resolution, even after a default change and a switch of script. *)
Theorem independent_of_display d e f w v :
  let shown:=applyFace (forFormat d f) f w in
  applyFace (forFormat e shown) shown v=applyFace (forFormat e f) f v.
Proof.
  cbn zeta. rewrite !inherited, all_logical_fields.
  rewrite (applied _ (applyFace _ _ _) v), (applied _ f v).
  unfold wantedFace. rewrite remains_configurable,all_logical_fields.
  destruct (configurable f) eqn:C;[reflexivity|].
  rewrite applied. unfold wantedFace. now rewrite C.
Qed.
Print Assumptions independent_of_display.
Print Assumptions all_logical_fields.

(* Interval policy for the primary queue, independent of the generated
   Clang table. Outside every interval the Western queue is selected.
   This is the application's policy, not a Unicode script database. *)
Local Set Warnings "-abstract-large-number".
Definition primaryIntervals : list (nat*nat) :=
  (4352,4607)::(11904,42191)::(43360,43391)::(44032,55295)::
  (63744,64255)::(65040,65055)::(65072,65135)::(65280,65519)::
  (110576,110959)::(127488,127743)::(131072,262143)::nil.
Fixpoint outsideAll cp (intervals:list (nat*nat)) :=
  match intervals with
  | []=>true
  | (lo,hi)::rest=>andb (negb (andb (Nat.leb lo cp) (Nat.leb cp hi))) (outsideAll cp rest)
  end.
Definition scriptOf cp := outsideAll cp primaryIntervals.
Lemma interval_dual cp intervals : negb (inRanges cp intervals)=outsideAll cp intervals.
Proof.
  induction intervals as [|[lo hi] xs IH];[reflexivity|].
  cbn [inRanges outsideAll]. destruct (andb (Nat.leb lo cp) (Nat.leb cp hi));[reflexivity|exact IH].
Qed.
Theorem class_from_codepoint cp : westernPoint cp=scriptOf cp.
Proof. unfold westernPoint. rewrite interval_dual. reflexivity. Qed.
(* The one-to-two code unit expansion here is the reference observation,
   not the boundary algorithm. A trailing high surrogate is a singleton. *)
Fixpoint labels (xs:Text) : list bool :=
  match xs with
  | []=>[]
  | x::rest=>
    match rest with
    | []=>[scriptOf x]
    | y::tail=>
      if andb (high x) (low y) then
        let b:=scriptOf (65536 + (x-55296)*1024 + (y-56320)) in b::b::labels tail
      else scriptOf x::labels rest
    end
  end.
Local Opaque scriptOf westernPoint high low.
Lemma pair_exact x y : paired x true y=andb (high x) (low y).
Proof. unfold paired. now destruct (high x). Qed.
Lemma two_labels x y tail :
  labels (x::y::tail)=
    if andb (high x) (low y) then
      let b:=scriptOf (surrogateValue x y) in b::b::labels tail
    else scriptOf x::labels (y::tail).
Proof. reflexivity. Qed.
Lemma one_label_per_unit : forall xs, length (labels xs)=length xs.
Proof.
  fix IH 1. intros [|x rest];[reflexivity|].
  pose proof (IH rest) as J. destruct rest as [|y tail];[reflexivity|].
  rewrite two_labels. destruct (andb (high x) (low y)); cbn [length];[now rewrite IH|now rewrite J].
Qed.
Fixpoint copies {A:Type} (n:nat) (x:A) : list A :=
  match n with 0=>[] | S k=>x::copies k x end.
Lemma copies_join {A:Type} k n (x:A) :
  copies k x++copies n x=copies (k+n) x.
Proof. induction k;cbn [app copies Nat.add];auto. now rewrite IHk. Qed.
Lemma copies_length {A:Type} n (x:A) : length (copies n x)=n.
Proof. induction n;cbn [copies length];auto. Qed.

(* Every event must be nonempty and contiguous, must agree at every
   position with the independent labels, and must end at a script change
   or the end of the slice. The relation does not mention the scanner. *)
Definition boundaryAfter (b:bool) (tail:list bool) : Prop :=
  match tail with []=>True | h::_=>h<>b end.
Inductive Covers : nat -> list bool -> list Visit -> Prop :=
| noVisits i : Covers i [] []
| nextVisit i n b tail rest :
    boundaryAfter b tail -> Covers (i+S n) tail rest ->
    Covers i (copies (S n) b++tail) (visit i (i+S n) b::rest).
Inductive Held (start:nat) : nat -> Pending -> list bool -> Prop :=
| idle : Held start start None []
| openRun n b : Held start (start+S n) (Some (start,b)) (copies (S n) b).
Definition scanLaw xs :=
  forall start p active prefix, Held start p active prefix ->
  Covers start (prefix++labels xs) (scanRuns xs p active).
Lemma extend_run xs start p active prefix side n :
  scanLaw xs -> Held start p active prefix ->
  Covers start (prefix++copies (S n) side++labels xs)
    (continueRun p active side (fun a=>scanRuns xs (p+S n) a)).
Proof.
  intros IH H. destruct H as [|k b].
  - cbn [continueRun app]. apply IH. constructor.
  - cbn [continueRun]. destruct side,b; cbn [negb].
    all: try (rewrite app_assoc,copies_join,<-assoc; apply IH; constructor).
    all: apply nextVisit;[cbn [boundaryAfter copies app];discriminate|apply IH; constructor].
Qed.
Lemma scan_two x y tail p active :
  scanRuns (x::y::tail) p active=
  if paired x true y then
    continueRun p active (westernPoint (surrogateValue x y))
      (fun a=>scanRuns tail (p+2) a)
  else continueRun p active (westernPoint x)
      (fun a=>scanRuns (y::tail) (p+1) a).
Proof. reflexivity. Qed.
Theorem maximal_runs : forall xs, scanLaw xs.
Proof.
  fix IH 1. intros [|x rest] start p active prefix H.
  { destruct H.
    + constructor.
    + cbn [scanRuns]. apply nextVisit;constructor. }
  pose proof (IH rest) as J. destruct rest as [|y tail].
  - cbn [scanRuns labels]. rewrite class_from_codepoint.
    exact (extend_run (scriptOf x) 0 J H).
  - rewrite scan_two,two_labels,pair_exact. destruct (andb (high x) (low y)).
    + rewrite class_from_codepoint.
      exact (extend_run (scriptOf (surrogateValue x y)) 1 (IH tail) H).
    + rewrite class_from_codepoint.
      exact (extend_run (scriptOf x) 0 J H).
Qed.
Print Assumptions maximal_runs.

Lemma reverse_order a b : Nat.leb b a=negb (Nat.ltb a b).
Proof. revert b. induction a;intros [|b];cbn [Nat.ltb Nat.leb];auto. Qed.
Lemma order_reversed a b : Nat.ltb b a=negb (Nat.leb a b).
Proof. rewrite reverse_order. now destruct (Nat.ltb b a). Qed.
Lemma in_range_length (text:Text) a z :
  Nat.leb a z=true -> Nat.leb z (length text)=true ->
  length (selected text a (z-a))=z-a.
Proof.
  intros L R. unfold selected. apply keep_length.
  rewrite (consumed _ _ (leb_chain _ _ _ L R)). exact (sub_le _ _ a R).
Qed.
Lemma nonstrict a z : Nat.ltb a z=true -> Nat.leb a z=true.
Proof. apply leb_chain,leb_step,leb_refl. Qed.

Definition runLaw text start stop trace :=
  match start,stop with
  | Offset a,Offset z=>
      if andb (Nat.ltb a z) (Nat.leb z (length text)) then
        let classes:=labels (selected text a (z-a)) in
        Covers a classes trace /\ a+length classes=z
      else trace=[]
  | _,_=>trace=[]
  end.
Theorem calls_in_order text a z : runLaw text a z (scriptRuns text a z).
Proof.
  destruct a as [|a],z as [|z];try reflexivity.
  cbn [scriptRuns runLaw]. rewrite (reverse_order a z),(order_reversed z (length text)).
  destruct (Nat.ltb a z) eqn:L;[|reflexivity].
  destruct (Nat.leb z (length text)) eqn:R;[|reflexivity].
  split.
  - exact (maximal_runs _ (idle a)).
  - rewrite one_label_per_unit,(in_range_length _ _ _ (nonstrict _ _ L) R).
    exact (split_order _ _ (nonstrict _ _ L)).
Qed.
Definition visitCall (a:Args F_Formatting_scriptRuns) :=
  let '(t,(lo,(hi,(visitor,_)))):=a in (visitor,scriptRuns (units (spelling t)) lo hi).
Theorem visit_from_call (a:Args F_Formatting_scriptRuns) :
  let '(t,(lo,(hi,(visitor,_)))):=a in
  fst (visitCall a)=visitor /\ runLaw (units (spelling t)) lo hi (snd (visitCall a)).
Proof. destruct a as [t [lo [hi [v []]]]]. split;[reflexivity|apply calls_in_order]. Qed.
Print Assumptions visit_from_call.

(* Observation of a batch of format changes, independent of how runs are
   formed. Each input label owns exactly one destination position. The
   only positions that may be skipped are those already at their target.
   None means that there is no former format (new text). *)
Inductive Renders (old:option CharFormat) : nat -> list CharFormat -> list FormatChange -> Prop :=
| finished i : Renders old i [] []
| skipSame i f tail rest :
    old=Some f -> Renders old (S i) tail rest ->
    Renders old i (f::tail) rest
| emitDifferent i k f tail rest :
    old<>Some f -> Renders old (i+S k) tail rest ->
    Renders old i (copies (S k) f++tail) (changeFace i (i+S k) f::rest).

Lemma skip_equal i n f tail rest :
  Renders (Some f) (i+n) tail rest -> Renders (Some f) i (copies n f++tail) rest.
Proof.
  revert i. induction n as [|n IH]; intros i H.
  - now rewrite <-plus_n_O in H.
  - apply skipSame;[reflexivity|]. apply IH. now rewrite <-plus_n_Sm in H.
Qed.
Definition deliverFace (old:option CharFormat) a z f :=
  match old with
  | None=>[changeFace a z f]
  | Some original=>appendIfChanged original a z f
  end.
Lemma render_span old i k f tail rest :
  Renders old (i+S k) tail rest ->
  Renders old i (copies (S k) f++tail) (deliverFace old i (i+S k) f++rest).
Proof.
  intro H. destruct old as [prior|];[|apply emitDifferent;[discriminate|exact H]].
  unfold deliverFace,appendIfChanged.
  destruct (formatEqual f prior) as [E|D].
  - subst. apply skip_equal. exact H.
  - apply emitDifferent;[congruence|exact H].
Qed.
Lemma append_empty {A:Type} (xs:list A) : xs++[]=xs.
Proof. induction xs as [|x xs IH]; [reflexivity|cbn [app];now rewrite IH]. Qed.
Lemma uniform_span old i z f : i<z ->
  Renders old i (copies (z-i) f) (deliverFace old i z f).
Proof.
  intro H. pose proof (split_order _ _ (nonstrict _ _ (proj1 (le_bool _ _) H))) as R.
  destruct (z-i) as [|k].
  - rewrite <-plus_n_O in R. subst z.
    pose proof (proj1 (le_bool _ _) H) as E. unfold Nat.ltb in *.
    pose proof (less_false i i (leb_refl i)) as N. unfold Nat.ltb in N. congruence.
  - rewrite <-R. pose proof (@render_span old i k f [] [] (finished old (i+S k))) as U.
    rewrite !append_empty in U. exact U.
Qed.

Lemma map_uniform {A B:Type} (f:A->B) i x tail :
  map f (copies i x++tail)=copies i (f x)++map f tail.
Proof. induction i;[reflexivity|]. cbn [copies app map]. now rewrite IHi. Qed.
Definition callback old base d f v :=
  deliverFace old (base+beginAt v) (base+stopAt v) (applyFace (forFormat d f) f (west v)).
Lemma target_resolved d f b : usable (authored f)=true ->
  targetFace d f b=applyFace (forFormat d f) f b.
Proof. intro H. unfold targetFace. now rewrite H,applied,inherited. Qed.
Lemma render_visits old base d f i cs vs :
  usable (authored f)=true -> Covers i cs vs ->
  Renders old (base+i) (map (targetFace d f) cs) (flat_map (callback old base d f) vs).
Proof.
  intros U H. induction H as [i|i k side tail rest D H IH];[constructor|].
  cbn [flat_map callback beginAt stopAt west]. rewrite map_uniform,(target_resolved _ _ _ U).
  unfold callback at 1. cbn [beginAt stopAt west]. rewrite assoc in IH |- *. apply render_span. exact IH.
Qed.
Print Assumptions render_visits.

(* Full-document input is compared to one desired format per original
   code unit. The separate zero-width notification is observable. *)
Definition activeScript f := andb (usable (authored f)) (configurable f).
Lemma fast_input_exact text f :
  fastInput text f=orb (vacant text) (negb (activeScript f)).
Proof.
  unfold fastInput,activeScript. rewrite script_eligible.
  pose proof (protected_exact f) as H.
  destruct (usesFallback f),(hasQueue f),(configurable f),(usable (authored f)),(vacant text);
    try reflexivity;discriminate.
Qed.
Lemma direct_exact f : directFormat f=negb (activeScript f).
Proof.
  unfold directFormat,activeScript. rewrite script_eligible,protected_exact.
  now destruct (usable (authored f)),(configurable f).
Qed.
Lemma active_usable f : activeScript f=true -> usable (authored f)=true.
Proof. unfold activeScript. now destruct (usable (authored f)). Qed.
Lemma inactive_target d f cs : activeScript f=false ->
  map (targetFace d f) cs=copies (length cs) f.
Proof.
  intro H.
  assert (E:forall w,targetFace d f w=f).
  { intro w. unfold activeScript in H. unfold targetFace,wantedFace.
    destruct (usable (authored f)),(configurable f);try discriminate;reflexivity. }
  induction cs as [|x xs IH];[reflexivity|]. cbn [map copies length]. now rewrite E,IH.
Qed.
Lemma callback_input d f vs :
  flat_map (callback None 0 d f) vs=map (emitInput (forFormat d f) f) vs.
Proof.
  induction vs as [|v vs IH];[reflexivity|].
  cbn [flat_map map]. now rewrite IH.
Qed.
Lemma scan_whole text :
  Covers 0 (labels text) (scriptRuns text (Offset 0) (Offset (length text))).
Proof.
  destruct text as [|x xs];[constructor|].
  unfold scriptRuns. rewrite never_self.
  replace (length (x::xs)-0) with (length (x::xs)) by reflexivity.
  change (Covers 0 (labels (x::xs)) (scanRuns (firstn (length (x::xs)) (x::xs)) 0 None)).
  pose proof (keep_prefix (x::xs) []) as K. rewrite append_empty in K. rewrite K.
  exact (maximal_runs _ (idle 0)).
Qed.
Definition inputLaw intMax text f d events :=
  if Nat.ltb (length text) intMax then
    match text with
    | []=>events=[changeFace 0 0 f]
    | _=>Renders None 0 (map (targetFace d f) (labels text)) events
    end
  else events=[].
Theorem resolve_input_exact intMax text f d :
  inputLaw intMax text f d (resolveInput intMax text f d).
Proof.
  unfold inputLaw,resolveInput. rewrite (reverse_order (length text) intMax).
  destruct (Nat.ltb (length text) intMax);[|reflexivity].
  rewrite fast_input_exact. destruct text as [|x rest];[reflexivity|].
  cbn [vacant orb negb]. destruct (activeScript f) eqn:A.
  - rewrite <-callback_input. exact (render_visits None 0 d f (active_usable _ A) (scan_whole _)).
  - rewrite (inactive_target _ _ _ A),one_label_per_unit.
    exact (@uniform_span None 0 (length (x::rest)) f (le_n_S _ _ (le_0_n _))).
Qed.
Print Assumptions resolve_input_exact.

(* Fragment.length() and fragment.text().size() are distinct observations.
   A short text value causes the script scanner to reject the slice.
   The direct-format branch never asks Qt for fragment text. *)
Definition expectedCells d f xs b a z :=
  if activeScript f then
    if Nat.leb (z-b) (length xs)
    then map (targetFace d f) (labels (selected xs (a-b) (z-a))) else []
  else copies (z-a) f.
Definition appendLaw d frag from_ to_ f changes :=
  match validFragment frag,fragmentBase frag,from_,to_,fragmentLength frag with
  | true,Offset b,Offset a,Offset z,Offset n=>
    if andb (andb (Nat.leb b a) (Nat.ltb a z)) (Nat.leb (z-b) n) then
      Renders (Some (fragmentFormat frag)) a
        (expectedCells d f (units (fragmentText frag)) b a z) changes
    else changes=[]
  | _,_,_,_,_=>changes=[]
  end.
Lemma local_offsets b a z :
  Nat.leb b a=true -> Nat.ltb a z=true ->
  Nat.ltb (a-b) (z-b)=true /\ z-b-(a-b)=z-a.
Proof.
  revert a z. induction b as [|b IH];intros [|a] [|z] H L;
    try discriminate;try (split;[exact L|reflexivity]).
  exact (IH a z H L).
Qed.
Lemma script_fragment d f old xs b a z :
  Nat.leb b a=true -> Nat.ltb a z=true -> activeScript f=true ->
  Renders (Some old) a (expectedCells d f xs b a z)
    (flat_map (changedRun (forFormat d f) f old b)
      (scriptRuns xs (Offset (a-b)) (Offset (z-b)))).
Proof.
  intros L R A. destruct (local_offsets _ _ _ L R) as [I J].
  unfold expectedCells,scriptRuns. rewrite A,(reverse_order (a-b) (z-b)),I,
    (order_reversed (z-b) (length xs)).
  destruct (Nat.leb (z-b) (length xs));[|constructor].
  pose proof (maximal_runs (selected xs (a-b) (z-b-(a-b))) (idle (a-b))) as V.
  pose proof (render_visits (Some old) b d f (active_usable _ A) V) as W.
  rewrite (split_order _ _ L),J in W. rewrite J. exact W.
Qed.
Theorem append_exact d frag from_ to_ f :
  appendLaw d frag from_ to_ f (formatChanges d frag from_ to_ f).
Proof.
  destruct frag as [valid base len text old].
  destruct valid,base as [|b],from_ as [|a],to_ as [|z],len as [|n]; try reflexivity.
  cbn [appendLaw formatChanges validFragment fragmentBase fragmentLength fragmentText fragmentFormat].
  rewrite (order_reversed b a),(reverse_order a z),(order_reversed (z-b) n).
  destruct (Nat.leb b a) eqn:L,(Nat.ltb a z) eqn:R,(Nat.leb (z-b) n);try reflexivity.
  cbn [negb orb andb]. rewrite direct_exact. destruct (activeScript f) eqn:A.
  - now apply script_fragment.
  - unfold expectedCells. rewrite A. exact (@uniform_span (Some old) a z f (proj2 (le_bool _ _) R)).
Qed.
Print Assumptions append_exact.

(* For a new input no positions may be skipped. Project the concrete
   text.mid arguments sent to QTextCursor::insertText, not a hypothetical
   reconstructed string. Keep the format attached to every code unit. *)
Definition payload (calls:list (Text*CharFormat)) := flat_map (@fst Text CharFormat) calls.
Definition attributesSent (calls:list (Text*CharFormat)) :=
  flat_map (fun item=>copies (length (fst item)) (snd item)) calls.
Lemma concatenate_slices text i n k :
  selected text i n ++ selected text (i+n) k=selected text i (n+k).
Proof.
  assert (E:forall i text,skipn (i+n) text=skipn n (skipn i (text:Text))).
  { intro j. induction j;intros [|x xs];try reflexivity;try apply IHj;now destruct n. }
  unfold selected. rewrite E. symmetry. apply concat_firstn.
Qed.
Lemma no_omission old i targets changes :
  Renders old i targets changes -> old=None -> forall text, i+length targets<=length text ->
  let calls:=map (insertion text) changes in
  payload calls=selected text i (length targets) /\ attributesSent calls=targets.
Proof.
  intros H. induction H as [i|i f tail rest E H IH|i k f tail rest D H IH].
  - intros. split;reflexivity.
  - intros;congruence.
  - intros absent text B. rewrite length_app,copies_length,assoc in B.
    destruct (IH absent text B) as [L R].
    assert (K:i+S k<=length text) by exact (trans (plus_left _ _) B).
    pose proof (in_range_length text i _ (le_plus i (S k)) (proj1 (le_bool _ _) K)) as M.
    rewrite sub_plus in M. cbn zeta. rewrite length_app,copies_length.
    change (selected text i (i+S k-i)++payload (map (insertion text) rest) =
              selected text i (S k+length tail) /\
            copies (length (selected text i (i+S k-i))) f ++ attributesSent (map (insertion text) rest) =
              copies (S k) f ++ tail).
    rewrite sub_plus,L,R,M,concatenate_slices. split;reflexivity.
Qed.
Lemma map_count {A B:Type} (f:A->B) xs : length (map f xs)=length xs.
Proof. induction xs;cbn [map length];auto. Qed.
Lemma whole_slice xs : selected xs 0 (length xs)=xs.
Proof.
  pose proof (keep_prefix xs []) as P. rewrite append_empty in P. exact P.
Qed.
Theorem inserted_units intMax attached text f prefs :
  let calls:=insertProse intMax attached text f prefs in
  if andb attached (Nat.ltb (length text) intMax) then
    payload calls=text /\ attributesSent calls=map (targetFace (defaultFonts prefs) f) (labels text)
  else calls=[].
Proof.
  cbn zeta. destruct attached;[|reflexivity].
  pose proof (resolve_input_exact intMax text f (defaultFonts prefs)) as H.
  unfold inputLaw in H. cbn [insertProse andb].
  destruct (Nat.ltb (length text) intMax);[|now rewrite H].
  destruct text as [|x xs];[rewrite H;split;reflexivity|].
  specialize (no_omission H eq_refl (x::xs)) as P.
  rewrite map_count,one_label_per_unit,whole_slice in P. exact (P (le_n _)).
Qed.
Print Assumptions inserted_units.

(* All preferences and QFont observations are free inputs. An existing
   nonempty list of blank names does not retry the legacy single-name key. *)
Definition retainNames (q:Queue) :=
  flat_map (fun x:Text=>match x with []=>[] | _=>[x] end) q.
Definition preferredQueue p :=
  let saved:=match savedQueue p with
    | []=>if legacyPresent p then [legacyName p] else []
    | names=>names
    end in
  match retainNames saved with
  | []=>match fallbackQueue p with []=>[fallbackName p] | names=>names end
  | names=>names
  end.
Lemma empty_names q : removeEmpty q=retainNames q.
Proof. unfold retainNames. induction q as [|[|x xs] q IH];cbn [removeEmpty vacant retainNames flat_map app] in *;congruence. Qed.
Theorem preferences_exact p :
  defaultFonts p=fonts (preferredQueue p) (savedEnglish p) /\ primaryNames (defaultFonts p)<>[].
Proof.
  unfold defaultFonts,preferredQueue. rewrite empty_names.
  replace (if andb (vacant (savedQueue p)) (legacyPresent p)
           then savedQueue p++[legacyName p] else savedQueue p)
    with (match savedQueue p with []=>if legacyPresent p then [legacyName p] else [] | names=>names end)
    by (destruct (savedQueue p),(legacyPresent p);reflexivity).
  destruct (retainNames _),(fallbackQueue p). all:split;[reflexivity|discriminate].
Qed.
Fixpoint member (q:Queue) name : Prop :=
  match q with []=>False | x::xs=>name=x \/ member xs name end.
Lemma has_name q e : containsName q e=true <-> member q e.
Proof.
  induction q as [|x q IH];[cbn [containsName member];intuition discriminate|].
  cbn [containsName member]. destruct (sameName x e) as [E|D].
  - subst. intuition.
  - intuition congruence.
Qed.
Lemma member_last q e x : member (q++[e]) x <-> member q x \/ x=e.
Proof.
  induction q;cbn [member app];[intuition|]. intuition.
Qed.
Lemma union_names q e x :
  member (if andb (negb (vacant e)) (negb (containsName q e)) then q++[e] else q) x <->
  member q x \/ (e<>[] /\ x=e).
Proof.
  destruct (containsName q e) eqn:C.
  - apply has_name in C.
    destruct e;cbn [vacant andb negb];intuition congruence.
  - destruct e as [|y ys];[cbn [vacant andb negb];intuition congruence|].
    cbn [vacant andb negb]. pose proof (member_last q (y::ys) x). intuition congruence.
Qed.
Theorem measured_names d f name :
  member (metricFamilies d f) name <->
    if configurable f then
      let choice:=wantedFonts d (authored f) in
      member (primaryNames choice) name \/ (englishName choice<>[] /\ name=englishName choice)
    else member (valueOr [] (familyProperty f)) name.
Proof.
  unfold metricFamilies. rewrite protected_exact,inherited.
  destruct (configurable f);[apply union_names|cbn [negb];intuition].
Qed.
Theorem includes_drawn_family d f w name :
  let shown:=applyFace (forFormat d f) f w in
  member (valueOr [] (familyProperty shown)) name ->
  member (metricFamilies d f) name.
Proof.
  cbn zeta. rewrite applied,inherited. intro M. apply (proj2 (measured_names d f name)). unfold wantedFace in M.
  destruct (configurable f);[|trivial].
  destruct (wantedFonts d (authored f)) as [[|a q] [|x e]],w;
    cbn [wantedNames primaryNames englishName familyProperty valueOr member] in *;intuition discriminate.
Qed.
Print Assumptions preferences_exact.
Print Assumptions includes_drawn_family.

(* Position arithmetic. In particular, the absolute base+i and base+j
   passed to append do not exceed the original signed endpoint. *)
Fixpoint inside (lo hi:nat) (old:CharFormat) (s:StyleSource) (changes:list FormatChange) : Prop :=
  match changes with
  | []=>True
  | c::rest=>lo<=atFrom c /\ atFrom c<atTo c /\ atTo c<=hi /\
      newFace c<>old /\ authored (newFace c)=s /\ inside (atTo c) hi old s rest
  end.
Fixpoint allAuthored s (cells:list CharFormat) : Prop :=
  match cells with
  | []=>True
  | c::rest=>authored c=s /\ allAuthored s rest
  end.
Lemma trailing_author s prior cells :
  allAuthored s (prior++cells) -> allAuthored s cells.
Proof.
  induction prior as [|x prior IH];[trivial|].
  cbn [app allAuthored]. intros [_ H]. exact (IH H).
Qed.
Lemma width_positive i k : i<i+S k.
Proof. rewrite <-plus_n_Sm. apply le_n_S,plus_left. Qed.
Lemma emitted_inside old i cells changes :
  Renders old i cells changes -> forall lo hi before s,
  old=Some before -> lo<=i -> i+length cells<=hi ->
  allAuthored s cells -> inside lo hi before s changes.
Proof.
  intro H. induction H as [i|i f tail rest E H IH|i k f tail rest D H IH];
    intros lo hi prior s O L R A.
  - exact I.
  - cbn [length] in R. rewrite <-plus_n_Sm in R.
    exact (IH lo hi prior s O (le_S _ _ L) R (proj2 A)).
  - rewrite length_app,copies_length,assoc in R.
    cbn [inside atFrom atTo newFace]. split;[exact L|]. split;[apply width_positive|].
    split;[exact (trans (plus_left _ _) R)|]. split;[congruence|].
    split;[exact (proj1 A)|]. apply IH;[exact O|constructor|exact R|].
    exact (trailing_author _ _ _ A).
Qed.
Lemma target_authored d f b : authored (targetFace d f b)=authored f.
Proof. unfold targetFace,wantedFace. now destruct (usable (authored f)),(configurable f). Qed.
Lemma source_map d f cs : allAuthored (authored f) (map (targetFace d f) cs).
Proof.
  induction cs as [|x xs IH];[constructor|].
  split;[apply target_authored|exact IH].
Qed.
Lemma source_copies k f : allAuthored (authored f) (copies k f).
Proof. induction k;cbn [copies allAuthored]; auto. Qed.
Lemma expected_inside d f xs b a z : Nat.leb b a=true -> Nat.ltb a z=true ->
  let cells:=expectedCells d f xs b a z in
  a+length cells<=z /\ allAuthored (authored f) cells.
Proof.
  intros L R. unfold expectedCells.
  pose proof (split_order _ _ (nonstrict _ _ R)) as T.
  destruct (activeScript f).
  - destruct (Nat.leb (z-b) (length xs)) eqn:X.
    + split;[|apply source_map].
      destruct (local_offsets _ _ _ L R) as [I J].
      rewrite map_count,one_label_per_unit,<-J,in_range_length;[now rewrite J,T|exact (nonstrict _ _ I)|exact X].
    + split;[|constructor]. cbn [length]. rewrite <-plus_n_O. apply le_bool. exact (nonstrict _ _ R).
  - split;[now rewrite copies_length,T|apply source_copies].
Qed.
Theorem format_range d frag a z f :
  inside a z (fragmentFormat frag) (authored f) (formatChanges d frag (Offset a) (Offset z) f).
Proof.
  pose proof (append_exact d frag (Offset a) (Offset z) f) as H.
  destruct frag as [valid [|b] [|n] text old],valid;try exact I.
  cbn [appendLaw validFragment fragmentBase fragmentLength fragmentText fragmentFormat] in H.
  destruct (Nat.leb b a) eqn:L,(Nat.ltb a z) eqn:R,(Nat.leb (z-b) n);
    cbn [andb] in H;try solve [rewrite H;exact I].
  destruct (expected_inside d f (units text) _ _ _ L R) as [B A].
  exact (@emitted_inside _ _ _ _ H a z old (authored f) eq_refl (le_n _) B A).
Qed.
Print Assumptions format_range.

(* Decode the argument trace without using a QTextCursor. Require a
   fresh point, a kept anchor and the format in that order. Paragraph
   updates form a separate suffix. A malformed call order does not
   silently count as a successful delivery. *)
Fixpoint readMoves (effects:list CursorOp) : list RawChange*list CursorOp :=
  match effects with
  | SetPoint a::KeepTo z::SetChars f::tail=>
      let '(xs,result):=readMoves tail in (rawChange a z f::xs,result)
  | _=>([],effects)
  end.
Fixpoint readMarks (effects:list CursorOp) : option (list ParagraphMark) :=
  match effects with
  | [EndBlock]=>Some []
  | SetPoint p::SetBlock f::tail=>
      match readMarks tail with Some rest=>Some ((p,f)::rest) | None=>None end
  | _=>None
  end.
Definition decodeBatch effects :=
  match effects with
  | []=>Some ([],[])
  | BeginBlock::body=>
    let '(changes,rest):=readMoves body in
    match readMarks rest with
    | Some markers=>Some (changes,markers)
    | None=>None
    end
  | _=>None
  end.
Lemma markers_delivered ms : readMarks (markFormats ms++[EndBlock])=Some ms.
Proof.
  induction ms as [|[p f] ms IH];[reflexivity|].
  change ((match readMarks (markFormats ms++[EndBlock]) with
          | Some rest=>Some ((p,f)::rest) | None=>None end)=Some ((p,f)::ms)).
  now rewrite IH.
Qed.
Lemma read_all changes rest :
  readMoves rest=([],rest) -> readMoves (setFormats changes++rest)=(changes,rest).
Proof.
  intro E. induction changes as [|[a z f] changes IH];[exact E|].
  change ((let '(xs,r):=readMoves (setFormats changes++rest) in (rawChange a z f::xs,r))=
          (rawChange a z f::changes,rest)).
  now rewrite IH.
Qed.
Theorem dispatch_exact changes markers :
  decodeBatch (applyFormats changes markers)=Some (changes,markers).
Proof.
  unfold applyFormats. destruct (andb (vacant changes) (vacant markers)) eqn:E.
  - destruct changes,markers;try discriminate;reflexivity.
  - unfold decodeBatch. rewrite read_all;[now rewrite markers_delivered|].
    destruct markers as [|[p f] rest]; reflexivity.
Qed.
Definition asRaw change :=
  rawChange (Offset (atFrom change)) (Offset (atTo change)) (newFace change).
Theorem append_dispatch d frag from_ to_ f prior markers :
  let batch:=prior++map asRaw (formatChanges d frag from_ to_ f) in
  exists emitted, decodeBatch (applyFormats batch markers)=Some (prior++map asRaw emitted,markers) /\
    appendLaw d frag from_ to_ f emitted.
Proof.
  cbn zeta. rewrite dispatch_exact. eexists. split;[reflexivity|apply append_exact].
Qed.
Print Assumptions append_dispatch.

(* Entry points and arguments come from the generated native signatures.
   Object reads are partial external observations. None outside a call
   means its reference could not be interpreted, never a successful no-op.
   In a cursor observation Some None is a real cursor with no document.
   No observer supplies a target format or a segmentation. *)
Record Observations := observations {
  scriptValue:forall tag,Object tag->option ScriptFonts;
  formatValue:forall tag,Object tag->option CharFormat;
  fragmentValue:forall tag,Object tag->option Fragment;
  changeList:forall tag,Object tag->option (list RawChange);
  markerList:forall tag,Object tag->option (list ParagraphMark);
  cursorFonts:forall tag,Object tag->option (option FontEnvironment)
}.
Arguments scriptValue _ {tag} _.
Arguments formatValue _ {tag} _.
Arguments fragmentValue _ {tag} _.
Arguments changeList _ {tag} _.
Arguments markerList _ {tag} _.
Arguments cursorFonts _ {tag} _.
Section Calls.
Variable qt:Observations.

Definition familyCall (a:Args F_ScriptFonts_families) :=
  let '(self,(side,_)):=a in
  match scriptValue qt self with Some d=>Some (families d side) | None=>None end.
Definition inheritCall (a:Args F_ScriptFonts_forFormat) :=
  let '(self,(style,_)):=a in
  match scriptValue qt self,formatValue qt style with
  | Some d,Some f=>Some (forFormat d f)
  | _,_=>None
  end.
Definition applyCall (a:Args F_ScriptFonts_apply) :=
  let '(self,(style,(side,_))) :=a in
  match scriptValue qt self,formatValue qt style with
  | Some d,Some f=>Some (applyFace d f side)
  | _,_=>None
  end.
Theorem family_from_call (a:Args F_ScriptFonts_families) :
  let '(self,(side,_)):=a in familyCall a=
    match scriptValue qt self with Some d=>Some (wantedNames d side) | None=>None end.
Proof.
  destruct a as [self [w []]]. unfold familyCall.
  destruct (scriptValue qt self);[now rewrite families_exact|reflexivity].
Qed.
Theorem inherit_from_call (a:Args F_ScriptFonts_forFormat) :
  let '(self,(style,_)):=a in
  inheritCall a=match scriptValue qt self,formatValue qt style with
  | Some d,Some f=>Some (wantedFonts d (authored f))
  | _,_=>None
  end.
Proof.
  destruct a as [self [f []]]. unfold inheritCall.
  destruct (scriptValue qt self),(formatValue qt f);try reflexivity. now rewrite inherited.
Qed.
Theorem apply_from_call (a:Args F_ScriptFonts_apply) :
  let '(self,(style,(side,_))) :=a in
  match scriptValue qt self,formatValue qt style with
  | Some d,Some f=>exists result,applyCall a=Some result /\
       result=wantedFace d f side /\ authored result=authored f
  | _,_=>applyCall a=None
  end.
Proof.
  destruct a as [self [style [w []]]]. unfold applyCall.
  destruct (scriptValue qt self),(formatValue qt style);try reflexivity.
  eexists. split;[reflexivity|]. split;[apply applied|apply all_logical_fields].
Qed.

Definition appendCall (a:Args F_Formatting_appendTextFormats) :=
  let '(runs,(fonts_,(frag,(lo,(hi,(style,_)))))):=a in
  match changeList qt runs,scriptValue qt fonts_,fragmentValue qt frag,formatValue qt style with
  | Some prior,Some d,Some src,Some f=>Some (prior++map asRaw (formatChanges d src lo hi f))
  | _,_,_,_=>None
  end.
Theorem append_from_call (a:Args F_Formatting_appendTextFormats) :
  let '(runs,(fonts_,(frag,(lo,(hi,(style,_)))))):=a in
  match changeList qt runs,scriptValue qt fonts_,fragmentValue qt frag,formatValue qt style with
  | Some prior,Some d,Some src,Some f=>
    exists emitted,appendCall a=Some (prior++map asRaw emitted) /\
      appendLaw d src lo hi f emitted /\
      match lo,hi with
      | Offset x,Offset y=>inside x y (fragmentFormat src) (authored f) emitted
      | _,_=>emitted=[]
      end
  | _,_,_,_=>appendCall a=None
  end.
Proof.
  destruct a as [runs [d [frag [lo [hi [f []]]]]]]. unfold appendCall.
  destruct (changeList qt runs),(scriptValue qt d),(fragmentValue qt frag) as [src|],
    (formatValue qt f);try reflexivity.
  eexists. split;[reflexivity|]. split;[apply append_exact|].
  destruct lo,hi;[| | |apply format_range];destruct src as [[] [] n t old];reflexivity.
Qed.
Definition resolveCall limit (a:Args F_Formatting_resolveInput) :=
  let '(text,(style,(fonts_,(emit,_)))):=a in
  match formatValue qt style,scriptValue qt fonts_ with
  | Some f,Some d=>Some (emit,resolveInput limit (units (spelling text)) f d)
  | _,_=>None
  end.
Theorem resolve_from_call limit (a:Args F_Formatting_resolveInput) :
  let '(text,(style,(fonts_,(emit,_)))):=a in
  match formatValue qt style,scriptValue qt fonts_ with
  | Some f,Some d=>exists events,resolveCall limit a=Some (emit,events) /\
      inputLaw limit (units (spelling text)) f d events
  | _,_=>resolveCall limit a=None
  end.
Proof.
  destruct a as [text [f [d [emit []]]]]. unfold resolveCall.
  destruct (formatValue qt f),(scriptValue qt d);try reflexivity.
  eexists. split;[reflexivity|apply resolve_input_exact].
Qed.
Definition insertCall limit (a:Args F_Formatting_insertProse) :=
  let '(cur,(text,(style,_))):=a in
  match cursorFonts qt cur,formatValue qt style with
  | Some (Some prefs),Some f=>Some (insertProse limit true (units (spelling text)) f prefs)
  | Some None,_=>Some []
  | _,_=>None
  end.
Theorem insert_from_call limit (a:Args F_Formatting_insertProse) :
  let '(cur,(text,(style,_))):=a in let xs:=units (spelling text) in
  match cursorFonts qt cur,formatValue qt style with
  | Some (Some prefs),Some f=>exists calls,insertCall limit a=Some calls /\
      if Nat.ltb (length xs) limit then
        payload calls=xs /\ attributesSent calls=map (targetFace (defaultFonts prefs) f) (labels xs)
      else calls=[]
  | Some None,_=>insertCall limit a=Some []
  | _,_=>insertCall limit a=None
  end.
Proof.
  destruct a as [cur [text [style []]]]. unfold insertCall.
  destruct (cursorFonts qt cur) as [[prefs|]|],(formatValue qt style) as [f|];try reflexivity.
  eexists. split;[reflexivity|].
  exact (inserted_units limit true (units (spelling text)) f prefs).
Qed.
Definition batchCall (a:Args F_Markdown_applyFormats) :=
  let '(cur,(chars,(marks,_))):=a in
  match changeList qt chars,markerList qt marks with
  | Some changes,Some markers=>Some (cur,applyFormats changes markers)
  | _,_=>None
  end.
Theorem batch_from_call (a:Args F_Markdown_applyFormats) :
  let '(cur,(chars,(marks,_))):=a in
  match changeList qt chars,markerList qt marks with
  | Some changes,Some markers=>exists effects,batchCall a=Some (cur,effects) /\
      decodeBatch effects=Some (changes,markers)
  | _,_=>batchCall a=None
  end.
Proof.
  destruct a as [cur [chars [marks []]]]. unfold batchCall.
  destruct (changeList qt chars),(markerList qt marks);try reflexivity.
  eexists. split;[reflexivity|apply dispatch_exact].
Qed.
End Calls.
Print Assumptions apply_from_call.
Print Assumptions append_from_call.
Print Assumptions resolve_from_call.
Print Assumptions insert_from_call.
Print Assumptions batch_from_call.

(* The suffix representation of the loop must justify both the original
   at(at) and its guarded lookahead. Prove the correspondence with indexed
   reads at every nonempty suffix, including the classification repeated
   after an inner break. No seam assumption is made on either endpoint. *)
Definition safeReads text a z :=
  z<=length text /\ forall prefix x tail,
    selected text a (z-a)=prefix++x::tail ->
    let p:=a+length prefix in
    a<=p /\ p<z /\ get text p=x /\ p+1<=z /\
    match tail with
    | []=>p+1=z
    | y::_=>p+1<z /\ get text (p+1)=y /\ p+2<=z
    end.
Lemma skip_twice (text:Text) i j :
  skipn (i+j) text=skipn j (skipn i text).
Proof.
  revert text. induction i;intros [|x xs];try reflexivity;try apply IHi; now destruct j.
Qed.
Lemma reads_from_units text a z : Nat.ltb a z=true -> Nat.leb z (length text)=true ->
  safeReads text a z.
Proof.
  intros AZ Z. split;[now apply le_bool|]. intros prefix x tail E p.
  pose proof (nonstrict _ _ AZ) as L. pose proof (in_range_length text a z L Z) as U.
  rewrite E,length_app in U.
  assert (B:p+S (length tail)=z).
  { unfold p. rewrite <-assoc. cbn [length] in U. rewrite U. exact (split_order _ _ L). }
  assert (D:skipn p text=x::(tail++skipn (a+(z-a)) text)).
  { unfold p. rewrite skip_twice,(concat_skipn text a (z-a)),E,<-app_assoc,drop_prefix. reflexivity. }
  split;[apply plus_left|].
  split;[rewrite <-B;apply width_positive|].
  split;[unfold get;now rewrite D|].
  split;[rewrite <-B;apply plus_both;[constructor|apply le_n_S, le_0_n]|].
  destruct tail as [|y ys];[exact B|].
  rewrite <-B. split.
  - cbn [length]. rewrite <- !plus_n_Sm,<-plus_n_O. apply le_n_S,le_n_S,plus_left.
  - split;[unfold get;now rewrite skip_twice,D|].
    apply plus_both;[constructor|apply le_n_S,le_n_S,le_0_n].
Qed.
Theorem safe_visit_call (a:Args F_Formatting_scriptRuns) :
  let '(t,(lo,(hi,_))):=a in
  let text:=units (spelling t) in
  match lo,hi with
  | Offset i,Offset j=>
      if andb (Nat.ltb i j) (Nat.leb j (length text)) then safeReads text i j
      else snd (visitCall a)=[]
  | _,_=>snd (visitCall a)=[]
  end.
Proof.
  destruct a as [t [[|i] [[|j] [v []]]]];try reflexivity.
  pose proof (visit_from_call (t,(Offset i,(Offset j,(v,tt))))) as [_ H].
  unfold runLaw in H. cbn zeta.
  destruct (Nat.ltb i j) eqn:L,(Nat.leb j (length (units (spelling t)))) eqn:R;
    try exact H. now apply reads_from_units.
Qed.
Print Assumptions safe_visit_call.
