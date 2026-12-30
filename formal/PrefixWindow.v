(* Window materialization. Row ownership is an arbitrary function of the
   current rank, not a value guessed from text, role or cache temperature. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Operations Rendering StringEditor NativeEdit
  Restriction Rank FenceLookup RankProgram NativeRank Balance TreeProgram
  RowIntervals SemanticInput IndexedRows Prefix PrefixProgram PrefixPath PrefixSplice.
Set Implicit Arguments.
Definition included lo hi i := andb (Nat.leb lo i) (Nat.ltb i hi).
Definition Event := (nat*Atom)%type.
Fixpoint emit xs i lo hi : list Event :=
  match xs with
  | []=>[]
  | x::tail=>
    let rest:=emit tail (S i) lo hi in
    if included lo hi i then (i,x)::rest else rest
  end.
Fixpoint slice t base lo hi : list Event :=
  match t with
  | Empty=>[]
  | Branch l x r _=>
    if orb (Nat.leb hi base) (Nat.leb (base+length (rows t)) lo) then [] else
    let mid:=base+length (rows l) in
    let tail:=slice r (S mid) lo hi in
    slice l base lo hi ++ (if included lo hi mid then (mid,x)::tail else tail)
  end.

Lemma outside xs lo hi : forall i, hi<=i \/ i+length xs<=lo -> emit xs i lo hi=[].
Proof.
  induction xs as [|x xs IH];intros i H;[reflexivity|].
  cbn [length] in H. cbn [emit]. unfold included.
  destruct H as [E|E].
  - rewrite (less_false _ _ (proj1 (le_bool _ _) E)).
    destruct (Nat.leb _ _);apply IH;left;now apply le_S.
  - rewrite <-plus_n_Sm in E. rewrite IH;[|right;exact E].
    assert (Q:S i<=lo) by (eapply trans;[apply plus_left|exact E]).
    rewrite (earlier_bound _ _ (proj1 (le_bool _ _) Q)). reflexivity.
Qed.
Lemma emit_join a b lo hi : forall i,
  emit (a++b) i lo hi=emit a i lo hi++emit b (i+length a) lo hi.
Proof.
  induction a as [|x xs IH];intro i;[now rewrite <-plus_n_O|].
  cbn [app emit length]. rewrite IH,<-plus_n_Sm. now destruct (included _ _ _).
Qed.
Theorem slice_ok t : forall base lo hi,
  slice t base lo hi=emit (rows t) base lo hi.
Proof.
  induction t as [|l L x r R m];intros i lo hi;[reflexivity|].
  cbn [slice]. destruct (Nat.leb hi i) eqn:H.
  - symmetry;apply outside;left;now apply le_bool.
  - destruct (Nat.leb (i+length _) lo) eqn:E.
    + symmetry;apply outside;right;now apply le_bool.
    + cbn [rows orb]. now rewrite emit_join,L,R.
Qed.

Inductive Kind := Prose | Open | Body | Close.
Record Cell := cell { ordinal:nat; kind:Kind; opening:option nat; identity:nat; owner:nat }.
Definition rankOf (c:Cursor) := option_map (@snd Marker nat) c.
Definition ownerOf (ids:nat->nat) (c:Cursor) :=
  match c with Some (_,i)=>ids i | None=>0 end.
Definition active (c:Cursor) := match c with Some _=>true | None=>false end.
Definition roleOf (before after:Cursor) :=
  if active before then if active after then Body else Close
  else if active after then Open else Prose.

(* The last closer keeps its owner for the emitted row and only then
   clears the running identity. This temporal ordering is observable. *)
Fixpoint visit ids events c current :=
  match events with
  | []=>[]
  | (i,x)::tail=>
    let d:=consume c i x in
    let role:=roleOf c d in
    let own:=match role with Open=>ids i | _=>current end in
    cell i role (if active c then rankOf c else rankOf d) (ids i) own::
      visit ids tail d (if active d then own else 0)
  end.

(* Reference: sequentially read the complete source. Derive the owner
   afresh from the unmatched marker, without carrying an identity. *)
Definition referenceCell ids c i x :=
  match c with
  | None=>match delimiter x with
    | None=>cell i Prose None (ids i) 0
    | Some _=>cell i Open (Some i) (ids i) (ids i)
    end
  | Some (m,r)=>
    let closesHere:=match delimiter x with Some t=>EditRender.closes m t | None=>false end in
    cell i (if closesHere then Close else Body) (Some r) (ids i) (ids r)
  end.
Fixpoint replay ids xs i lo hi c : list Cell :=
  match xs with
  | []=>[]
  | x::tail=>let rest:=replay ids tail (S i) lo hi (consume c i x) in
        if included lo hi i then referenceCell ids c i x::rest else rest
  end.
Lemma step ids i x tail c :
  visit ids ((i,x)::tail) c (ownerOf ids c) =
  referenceCell ids c i x::visit ids tail (consume c i x) (ownerOf ids (consume c i x)).
Proof.
  cbn [visit]. unfold referenceCell,consume.
  destruct c as [[m r]|],(delimiter x) as [t|];try reflexivity.
  now destruct (closes m t).
Qed.
Lemma beyond ids xs hi lo : forall i c, hi<=i -> replay ids xs i lo hi c=[].
Proof.
  induction xs;intros i c H;[reflexivity|]. cbn [replay]. unfold included.
  rewrite (less_false _ _ (proj1 (le_bool _ _) H)).
  destruct (Nat.leb _ _);apply IHxs;now apply le_S.
Qed.

Lemma remaining a b : a<=b -> a-b=0.
Proof.
  revert a. induction b;intros [|x] H;try reflexivity;[inversion H|].
  exact (IHb x (le_S_n _ _ H)).
Qed.
Lemma restrict_rows ids xs lo hi : forall i c,
  let atEntry:=walk (firstn (lo-i) xs) i c in
  visit ids (emit xs i lo hi) atEntry (ownerOf ids atEntry)=replay ids xs i lo hi c.
Proof.
  induction xs as [|x xs IH];intros i c;cbn zeta;[reflexivity|].
  destruct (Nat.leb hi i) eqn:E.
  - apply le_bool in E. rewrite beyond by exact E. rewrite outside;[reflexivity|now left].
  - cbn [emit replay]. unfold included at 1 2.
    destruct (Nat.leb lo i) eqn:A.
    + apply le_bool in A. rewrite (remaining A).
      assert (U:Nat.ltb i hi=true) by (apply le_bool;exact (Address.beyond _ _ E)).
      rewrite U. cbn [andb firstn walk]. rewrite step.
      specialize (IH (S i) (consume c i x)). rewrite (remaining (le_S _ _ A)) in IH.
      cbn [firstn walk] in IH. now rewrite IH.
    + assert (D:lo-i=S (lo-S i)).
      { pose proof (Address.beyond _ _ A) as H.
        clear -H. revert lo H. induction i;intros [|n] H;try solve [inversion H].
        - now destruct n.
        - exact (IHi n (le_S_n _ _ H)). }
      rewrite D. cbn [andb firstn walk]. apply IH.
Qed.

Definition visible ids t lo hi :=
  let c:=fst (prefix t lo 0 None) in
  visit ids (slice t 0 lo hi) c (ownerOf ids c).
Theorem window_ok ids t lo hi : sound t ->
  visible ids t lo hi = replay ids (rows t) 0 lo hi None.
Proof.
  intro H. unfold visible. rewrite (prefix_ok _ H),slice_ok.
  pose proof (restrict_rows ids (rows t) lo hi 0 None) as E.
  rewrite RetainedRows.minus_zero in E. exact E.
Qed.
Print Assumptions window_ok.

(* Negative int arguments have no natural representation. The implementation
   returns the empty window before subtracting the two signed ranks. *)
Definition request ids t lo hi :=
  match lo,hi with
  | Some a,Some b =>
    if orb (Nat.ltb b a) (Nat.ltb (length (rows t)) b) then [] else visible ids t a b
  | _,_=>[]
  end.
Definition specification ids xs lo hi :=
  match lo,hi with
  | Some a,Some b=>
    if andb (Nat.leb a b) (Nat.leb b (length xs)) then replay ids xs 0 a b None else []
  | _,_=>[]
  end.
Lemma accepted ids t lo hi : sound t ->
  request ids t lo hi=specification ids (rows t) lo hi.
Proof.
  intro H. destruct lo as [a|],hi as [b|];try reflexivity.
  unfold request,specification. rewrite (window_ok ids t _ _ H).
  destruct (Nat.leb a b) eqn:A.
  - rewrite (less_false _ _ A). cbn [orb andb].
    destruct (Nat.leb b (length _)) eqn:B.
    + now rewrite (less_false _ _ B).
    + assert (K:Nat.ltb (length (rows t)) b=true) by
        (apply le_bool;now apply Address.beyond). now rewrite K.
  - assert (K:Nat.ltb b a=true) by (apply le_bool;now apply Address.beyond).
    now rewrite K.
Qed.

Theorem after_edits broken limit d commands :
  size (source d)<=limit -> Edges.includesCR (units (source d))=false ->
  let fresh:=productionAtom broken limit in
  let input:=map fresh (physical (units (source d))) in
  let final:=units (source (result limit d commands)) in
  exists start next, indexBuild input=Some start /\
    applyIndex indexed fresh limit d start commands=Some next /\
    forall ids lo hi,request ids next lo hi=
      specification ids (map (tokenize broken) (physical final)) lo hi.
Proof.
  intros B C fresh input final.
  destruct (@source_prefix broken limit d commands B C) as [start [next [A [E [H [J [K _]]]]]]].
  exists start,next. split;[exact A|]. split;[exact E|]. intros.
  now rewrite accepted,K,J.
Qed.
Print Assumptions after_edits.
