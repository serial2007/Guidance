(* Editor::publishSlice uses an ordered half-open source interval. A
   backwards selection may give rise to this interval, but a backwards
   pair of *arguments* is an error. The underlying source writer does
   not move the GUI caret or record undo. The Machine below observes the
   corresponding single logical Write, before dependent footer updates. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native Operations Rendering Schedule
  StringEditor NativeEdit Selection Restriction Rank Balance Bridge
  IndexedRows Pieces Reload KeptRuns DirectUpdate Damage Functions
  NativeEntries CommandProgram Commands UnifiedEdit.
Set Implicit Arguments.

Definition sliceRequest (reverse:bool) (a:Args F_Editor_publishSlice) :=
  let '(_, (first,(last,(text,_)))):=a in
  match first,last with
  | Offset p,Offset z =>
    if Nat.leb p z then Write (choose reverse p z) (spelling text) else Redraw
  | _,_ => Redraw
  end.

Definition sliceDocument limit d (a:Args F_Editor_publishSlice) :=
  let '(_, (first,(_, (text,_)))):=a in
  match submitSlice limit d a,first with
  | Some staged,Offset p=>replace d (asString staged) (p+size (spelling text))
  | _,_=>d
  end.

Lemma ordered_bounds s p z reverse :
  Nat.leb p z=true ->
  bounds s (choose reverse p z)=
    if Nat.leb z (size s) then Some (p,z-p) else None.
Proof.
  intro L. unfold bounds. destruct (edges p z reverse L) as [A B].
  destruct reverse;cbn [choose anchor focus] in *; now rewrite A,B.
Qed.

(* Use the exact returned code units to produce the incremental input.
   A failed attempt retains the entire previous Machine, including its
   rows. The independent reference uses the pre-call arguments alone. *)
Definition sliceMachine broken cfg limit m a :=
  match submitSlice limit (logic m) a with
  | None=>m
  | Some _=>
    let d:=sliceDocument limit (logic m) a in
    let atoms:=relex broken (physical (inputUnits d)) (lexicon m) in
    machine d atoms (update paintRow keyEq cfg (liveKeys cfg atoms) (installed m))
  end.

(* Logical UTF-16 bytes. A byte here is part of a QChar, independent of
   the on-disk codec. In particular no normalization of code units occurs. *)
Fixpoint concatenate a b :=
  match a with
  | EmptyString=>b
  | String ch tail=>String ch (concatenate tail b)
  end.
Lemma concatenate_units a b :
  units (concatenate a b)=units a++units b.
Proof.
  induction a as [|ch rest IH];[reflexivity|].
  change (unit ch::units (concatenate rest b)=unit ch::(units rest++units b)).
  now rewrite IH.
Qed.

Definition sliceAllowed limit d (a:Args F_Editor_publishSlice) :=
  let '(_, (first,(last,(text,_)))):=a in
  match first,last with
  | Offset p,Offset z =>
    let n:=size (source d) in
    p<=z /\ z<=n /\ n<=limit /\ n-(z-p)+size (spelling text)<=limit /\
    seam (units (source d)) p=true /\ seam (units (source d)) z=true
  | _,_=>False
  end.

Require Import Origins.
Lemma unchanged_gaps p r :
  gaps (p+0+r) (p+0+r) 0 0 (sides p 0 0 r)=Some [].
Proof.
  unfold sides. rewrite <-!plus_n_O.
  assert (P:permits 0 (p+r) 0 p=true) by
    (apply in_grant; [constructor|apply plus_left]).
  assert (T:permits p (p+r) p r=true) by (apply in_grant;constructor).
  destruct (Nat.eqb p 0) eqn:A, (Nat.eqb r 0) eqn:B;
    try (apply eqb_true in A;subst p);
    try (apply eqb_true in B;subst r);
    cbn [app gaps Nat.add] in *;rewrite ?P,?T,<-?plus_n_O,?leb_refl;
    unfold issueGap;rewrite ?self_equal;reflexivity.
Qed.

Theorem slice_authority p n k r :
  gaps (p+n+r) (p+k+r) 0 0 (sides p n k r) =
  Some (if andb (Nat.eqb n 0) (Nat.eqb k 0) then [] else [grant p (p+n)]).
Proof.
  destruct n,k; [apply unchanged_gaps| | |];
   apply gap_from_selection;intuition discriminate.
Qed.

Definition sourceSlice (self:Object C_Editor_936a161c3931) p z value rich :
  Args F_Editor_publishSlice := (self,(Offset p,(Offset z,(value,(rich,tt))))).

(* Edit::replace enters PieceText::replace only for a non-identical
   proposal. Check that call's destination rank, selected substring and
   storage guard, including QString::isValidUtf16. The source itself
   is unrestricted. The piece index may use INT_MAX, while the editor
   reserves the last position and checks against INT_MAX - 1. *)
Require Import Edges SourceCallProgram.
Lemma piece_boundary old i : Nat.leb i (length old)=true ->
  pieceBoundary old i=seam old i.
Proof.
  intro H. unfold pieceBoundary,seam,intactBoundary. rewrite (less_false _ _ H).
  destruct (orb _ _);[reflexivity|]. cbn [orb].
  set (a:=get old (i-1)). set (b:=get old i).
  destruct (Nat.eqb a 13) eqn:R.
  - apply eqb_true in R. rewrite R. now destruct (Nat.eqb b 10).
  - now destruct (high a),(low b).
Qed.

Lemma piece_gate limit s p z v :
  Nat.leb p z=true -> Nat.leb z (length s)=true ->
  Nat.leb (length s-(z-p)+length v) limit=true ->
  seam s p=true -> seam s z=true ->
  pieceAllowed limit s (Some p) (Some (z-p)) v=scalarInput v.
Proof.
  intros P Z N A B. pose proof (leb_chain _ _ _ P Z) as L.
  pose proof (suffix_fits _ _ _ N) as K.
  unfold pieceAllowed. rewrite (less_false _ _ L), (less_false _ _ (sub_le _ _ p Z)),
     (less_false _ _ K),(split_order _ _ P),
     (piece_boundary _ _ L),(piece_boundary _ _ Z),A,B.
  now destruct (scalarInput v),(Nat.eqb (z-p) 0).
Qed.

Definition middleValue (old proposed:Text) p z :=
  selected proposed p (length proposed-p-(length old-z)).
Lemma candidate_value (s v:Text) p z :
  Nat.leb p z=true -> Nat.leb z (length s)=true ->
  middleValue s (firstn p s++v++skipn z s) p z=v.
Proof.
  intros P Z. pose proof (keep_length s p (leb_chain _ _ _ P Z)) as L.
  unfold middleValue. rewrite !length_app,L, (consumed s z Z),sub_plus,cancel_end.
  pose proof (copy_exact (firstn p s) v (skipn z s)) as E. now rewrite L in E.
Qed.

Definition checkedSlice limit d (a:Args F_Editor_publishSlice) :=
  let old:=units (source d) in
  let '(_, (first,(last,_))):=a in
  match submitSlice limit d a,first,last with
  | Some candidate,Offset p,Offset z=>
    if sameText old candidate then Some old else
    let v:=middleValue old candidate p z in
    if pieceAllowed (S limit) old (Some p) (Some (z-p)) v
    then Some candidate else None
  | _,_,_=>None
  end.

Definition storageAccepts d (a:Args F_Editor_publishSlice) :=
  let '(_, (first,(last,(text,_)))):=a in
  let old:=units (source d) in let v:=units (spelling text) in
  match first,last with
  | Offset p,Offset z=>
    if sameText old (firstn p old++v++skipn z old) then true else scalarInput v
  | _,_=>false
  end.

Theorem checked_slice limit d a :
  checkedSlice limit d a =
  if storageAccepts d a then submitSlice limit d a else None.
Proof.
  destruct a as [self [[neg|p] [[bad|z] [text [rich []]]]]];try reflexivity.
  cbn [checkedSlice submitSlice storageAccepts]. rewrite arbitrary_slice.
  cbn [Commands.expected]. set (s:=units (source d)). set (v:=units (spelling text)).
  destruct (andb _ _) eqn:H.
  - apply andb_iff in H as [L R]. apply andb_iff in L as [P Z].
    apply andb_iff in R as [N S]. apply andb_iff in N as [_ K].
    apply andb_iff in S as [A B].
    destruct (sameText s (firstn p s ++ v ++ skipn z s)) as [E|].
    + exact (f_equal (@Some Text) E).
    + rewrite (candidate_value s v _ _ P Z),(piece_gate (Datatypes.S limit) s p z v P Z (leb_step _ _ K) A B).
      reflexivity.
  - now destruct (if sameText _ _ then true else scalarInput v).
Qed.

(* Both old readers must miss. This domain includes raw marker
   prefixes and unrelated comments anywhere in the same document. *)

Lemma remaining_zero len z :
  Nat.leb z len=true -> Nat.eqb (len-z) 0=Nat.eqb z len.
Proof. revert z. induction len;intros [|z];try reflexivity;[discriminate|apply IHlen]. Qed.
Lemma unchanged_length k n :
  Nat.eqb k (k+n)=Nat.eqb n 0.
Proof. induction k;[now destruct n|apply IHk]. Qed.
Lemma covers_whole (old v:Text) p z :
  Nat.leb z (length old)=true ->
  coversOutput p (length v) (length (firstn p old++v++skipn z old))=
    andb (Nat.eqb p 0) (Nat.eqb z (length old)).
Proof.
  intro H. destruct p;[|reflexivity].
  cbn [firstn app]. unfold coversOutput.
  now rewrite length_app,(consumed old _ H),unchanged_length,remaining_zero.
Qed.

(* Record the exact argument awaiting commit. A nonempty list of
   changes can require another, dependent edit of Guidance metadata.
   Retain that obligation instead of treating the candidate as final. *)
Record Preparation := prepare {
  candidate:Text; companion:option string; reconcile:bool
}.
Definition prepareSlice limit d (a:Args F_Editor_publishSlice) :=
  let '(_, (first,(last,(_,(rich,_))))) := a in
  let old:=units (source d) in
  match checkedSlice limit d a,first,last with
  | Some next,Offset p,Offset z=>
    let receipts:=if sameText old next then []
                  else [(p,length (middleValue old next p z))] in
    Some (prepare next rich (reconcileRequired old next receipts))
  | _,_,_=>None
  end.

Definition requiredSlice limit d (a:Args F_Editor_publishSlice) :=
  let '(_, (first,(last,(text,(rich,_))))) := a in
  let old:=units (source d) in let v:=units (spelling text) in
  match first,last,Commands.expected limit old first last v with
  | Offset p,Offset z,Some target =>
    if sameText old target then Some (prepare old rich false)
    else if scalarInput v then
       Some (prepare target rich
          (andb (negb (andb (Nat.eqb p 0) (Nat.eqb z (length old)))) (hasLegacyFooter old)))
    else None
  | _,_,_=>None
  end.

Theorem prepare_exact limit d a :
  prepareSlice limit d a=requiredSlice limit d a.
Proof.
  destruct a as [self [first [last [text [rich []]]]]].
  unfold prepareSlice. rewrite checked_slice.
  destruct first as [neg|p],last as [bad|z];try reflexivity.
  cbn [requiredSlice storageAccepts submitSlice]. rewrite arbitrary_slice.
  cbn [Commands.expected]. set (s:=units (source d)). set (v:=units (spelling text)).
  destruct (andb _ _) eqn:H.
  - apply andb_iff in H as [L _]. apply andb_iff in L as [P Z].
    destruct (sameText s (firstn p s ++ v ++ skipn z s)) as [E|D] eqn:Eql.
    + cbn beta iota. rewrite Eql,<-E. reflexivity.
    + destruct (scalarInput v);[|reflexivity]. cbn beta iota. rewrite Eql.
      rewrite (candidate_value s v _ _ P Z).
      unfold reconcileRequired. rewrite (covers_whole s v p z Z).
      now destruct (andb (Nat.eqb p 0) (Nat.eqb z (length s))).
  - now destruct (if sameText _ _ then true else scalarInput v).
Qed.

(* Both version reads come from the imported Edit::commit and publish.
   A rejected stage never reaches assembly. If assembly calls the owner
   updater, stop at that call, without guessing its output or recording
   a publication. A completed write carries the exact companion and
   advances the lifetime token even for equal spelling. *)
Require Import Lifetime.
Inductive SourceResult :=
| Refused
| OwnerUpdate (next:Text) (rich:option string)
| Installed (next:Text) (rich:option string) (nextTicket:Ticket).
Definition finishSource ceiling issued first last (work:option Preparation) :=
  match work with
  | None=>Refused
  | Some prep=>
    if nativeCurrent (ownerMatch issued first) true true (snd issued) (snd first)
    then if reconcile prep then OwnerUpdate (candidate prep) (companion prep)
         else if nativePublish (ownerMatch issued last) true (snd issued) (snd last)
              then Installed (candidate prep) (companion prep) (bump ceiling last)
              else Refused
    else Refused
  end.

Definition commitSlice limit ceiling issued first last d a :=
  finishSource ceiling issued first last (prepareSlice limit d a).
Definition equalTicket (x y:Ticket) : {x=y}+{x<>y}.
Proof. repeat decide equality. Defined.

Lemma check_current issued version :
  nativeCurrent (ownerMatch issued version) true true (snd issued) (snd version)=
    if equalTicket issued version then true else false.
Proof.
  unfold nativeCurrent,ownerMatch,publishable.
  destruct (equalTicket _ _) as [->|D];[now rewrite !self_equal|].
  destruct (Nat.eqb (fst issued) (fst version)) eqn:A;[|reflexivity].
  destruct (Nat.eqb (snd issued) (snd version)) eqn:B;[|reflexivity].
  apply eqb_true in A,B. destruct issued,version. cbn [fst snd] in *. congruence.
Qed.
Theorem commit_slice limit ceiling issued first last d a :
  commitSlice limit ceiling issued first last d a =
  match requiredSlice limit d a with
  | None=>Refused
  | Some prep=>
    if equalTicket issued first then
      if reconcile prep then OwnerUpdate (candidate prep) (companion prep)
      else if equalTicket issued last then
        Installed (candidate prep) (companion prep) (bump ceiling issued)
      else Refused
    else Refused
  end.
Proof.
  unfold commitSlice,finishSource. rewrite prepare_exact.
  destruct (requiredSlice _ _ _) as [p|];[|reflexivity].
  unfold nativePublish. rewrite !check_current.
  destruct (equalTicket issued first);[|reflexivity].
  destruct (reconcile p);[reflexivity|].
  now destruct (equalTicket issued last) as [->|].
Qed.

Definition storedMachine broken cfg limit m a :=
  match checkedSlice limit (logic m) a with
  | Some _=>sliceMachine broken cfg limit m a
  | None=>m
  end.
Definition storedRequest d reverse a :=
  if storageAccepts d a then sliceRequest reverse a else Redraw.

(* In an uninterrupted call the stage result and the direct projection
   agree. Both rejection and the separate metadata obligation are
   explicit, even for arguments that pass the raw interval checks. *)

(* Editor::spelling. An arbitrary sequence of signed change records is
   admissible exactly when it cuts out an ordered partition of this
   particular old spelling. The decomposition is recovered by induction,
   without receiving a partition or target as an additional argument. *)
Fixpoint planChanges base p : list FrozenChange :=
  match p with
  | Tail _=>[]
  | Change keep erased added rest=>
    let p:=base+length keep in
    (Some p,Some (length erased),added)::planChanges (p+length erased) rest
  end.
Lemma poisoned_plan old p : forall base, submitAll old base p None=None.
Proof. induction p;[reflexivity|intro base;apply IHp]. Qed.
Lemma planned_spelling old p :
  forall base acc, spellChanges old (planChanges base p) acc=submitAll old base p acc.
Proof.
  induction p;intros base acc;[reflexivity|].
  cbn [planChanges spellChanges submitAll].
  destruct (nativeReplace _ _ _ _ _);[apply IHp|symmetry;apply poisoned_plan].
Qed.
Lemma selected_size (old:Text) p n :
  Nat.leb (p+n) (length old)=true -> length (selected old p n)=n.
Proof.
  intro H. unfold selected. apply keep_length.
  rewrite consumed;[now apply suffix_fits|exact (leb_chain _ _ _ (le_plus _ _) H)].
Qed.
Lemma recover_changes old changes : forall cursor prefix target,
  spellChanges old changes (Some (cursor,prefix))=Some target ->
  exists p, before p=skipn cursor old /\ target=prefix++after p /\
            NativeEdit.legal old cursor p /\ planChanges cursor p=changes.
Proof.
  induction changes as [|[[[at_|] [n|]] v] rest IH];intros cursor prefix target;
    try solve [discriminate].
  - cbn [spellChanges nativeCommit]. intro H. injection H as H.
    exists (Tail (skipn cursor old)). repeat split;now symmetry.
  - cbn [spellChanges]. unfold nativeReplace.
    destruct (permits cursor (length old) at_ n) eqn:A,
      (seam old at_) eqn:L,(seam old (at_+n)) eqn:R;try discriminate.
    cbn [negb]. intro H. destruct (IH _ _ _ H) as [p [X [Y [Z T]]]].
    destruct (grant_inside _ _ _ _ A) as [C [P N]].
    pose proof (split_order _ _ C) as Q.
    assert (K:length (selected old cursor (at_-cursor))=at_-cursor).
    { apply selected_size. now rewrite Q. }
    pose proof (selected_size old at_ n (add_within _ _ _ P N)) as B.
    exists (Change (selected old cursor (at_-cursor)) (selected old at_ n) v p).
    cbn [before after NativeEdit.legal planChanges]. rewrite K,B,Q,X,T.
    split.
    + rewrite <-concat_skipn. pose proof (concat_skipn old cursor (at_-cursor)) as E.
      now rewrite Q in E.
    + split;[unfold selected;now rewrite Y,<-!app_assoc|auto].
Qed.

Theorem spelling_contract old announced changes result :
  spellFrozen old announced changes=Some result <->
  exists p, before p=old /\ after p=result /\ NativeEdit.legal old 0 p /\
            planChanges 0 p=changes /\ announced=Some (length result).
Proof.
  unfold spellFrozen. split.
  - destruct (spellChanges _ _ _) as [output|] eqn:E,announced as [n|];try discriminate.
    destruct (Nat.eqb (length output) n) eqn:G;[|discriminate].
    apply eqb_true in G. intro H. injection H as H. subst n result.
    destruct (@recover_changes old changes _ _ _ E) as [p [A [B [C D]]]].
    exists p. repeat split;try assumption. now symmetry.
  - intros [p [<- [<- [L [<- ->]]]]]. rewrite planned_spelling,native_all_edits;
      [now rewrite self_equal|assumption].
Qed.

(* Objects retain their native type tags in the unified argument space.
   These observations expose only the read fields, including constData
   identity. They do not supply an accepted edit, grants, or a result. *)
Record SourceInput := sourceInput {
  contents:Document; dataId:nat; savedRich:option string
}.
Record FrozenInput := frozenInput {
  basis:string; basisId:nat; announced:Argument;
  changesAt:list (Argument*Argument*option string);
  keptAt:list (Argument*Argument*Argument)
}.
Record SourceReads := sourceReads {
  readSource:Object C_SourceEdit_Document_06d41a5eb464->SourceInput;
  readDraft:Object C_const_Frozen_9c56791e4991->option FrozenInput;
  readPaired:Object C_const_std_optional_QString_f43389f24754->option (option string)
}.
Definition unsigned arg :=
  match arg with Negative _=>None | Offset i=>Some i end.
Definition changeAt (c:Argument*Argument*option string) : FrozenChange :=
  let '(p,n,text):=c in (unsigned p,unsigned n,units (spelling text)).
Definition draftSpelling snapshot :=
  match snapshot with
  | None=>None
  | Some frozen=>spellFrozen (units (basis frozen)) (unsigned (announced frozen))
                    (map changeAt (changesAt frozen))
  end.
Definition spellCall reads (a:Args F_Editor_spelling) :=
  draftSpelling (readDraft reads (fst a)).
Definition representsDraft frozen p :=
  before p=units (basis frozen) /\ NativeEdit.legal (before p) 0 p /\
  planChanges 0 p=map changeAt (changesAt frozen) /\
  announced frozen=Offset (length (after p)).

Definition frozenGate doc frozen (paired:option (option string)) :=
  acceptsFrozen true
    (sameSnapshot (size (source (contents doc))) (size (basis frozen)) (dataId doc) (basisId frozen))
    (Nat.eqb (size (spelling (savedRich doc))) 0)
    (match paired with Some _=>true | None=>false end).

Definition proposalCall reads (a:Args F_Editor_publishFrozen) :=
  let '(doc,(draft,(paired,_))):=a in
  let d:=readSource reads doc in let rich:=readPaired reads paired in
  match readDraft reads draft with
  | None=>None
  | Some f=>if frozenGate d f rich then
       match spellCall reads (draft,tt) with
       | None=>None
       | Some next=>Some (f,next,frozenCompanion rich) end
     else None
  end.

(* Test buffer identity, not string equality. In particular two equal
   texts with distinct buffers cannot exchange a pending draft. *)

Require Import Grants GrantProgram Proposal.
Fixpoint readRuns (items:list (Argument*Argument*Argument)) : option (list Retained) :=
  match items with
  | []=>Some []
  | (Offset x,Offset y,Offset n)::tail=>
    match readRuns tail with None=>None | Some runs=>Some (run x y n::runs) end
  | _=>None
  end.

(* A raw range is emitted together with its grant. Delta.before is
   relative to the unchanged old document. The private piece tree
   instead uses the rank after the preceding changes. *)
Fixpoint alignedGrants gs (ds:list Delta) :=
  match gs,ds with
  | [],[]=>True
  | g::tail,Some (x,_,n,_)::rest=>
       lo g=x /\ hi g=x+n /\ alignedGrants tail rest
  | _,_=>False
  end.
Lemma gap_delta x y a b gs ds :
  x<=a -> alignedGrants gs ds ->
  alignedGrants (issueGap x y a b gs) (issueDelta x y a b ds).
Proof.
  intros X L. unfold issueGap,issueDelta.
  destruct (andb _ _);[exact L|]. cbn [alignedGrants lo hi].
  rewrite (split_order _ _ (proj1 (le_bool _ _) X)). auto.
Qed.
Theorem grants_and_deltas n m runs : forall x y gs,
  gaps n m x y runs=Some gs ->
  alignedGrants gs (rawDeltas n m x y runs).
Proof.
  induction runs as [|[a b k] tail IH];intros x y gs.
  - cbn [gaps rawDeltas]. destruct (Nat.leb x n) eqn:X,(Nat.leb y m);try discriminate.
    intro H. injection H as H. subst gs. apply gap_delta;[now apply le_bool|exact I].
  - cbn [gaps rawDeltas]. destruct (permits x n a k) eqn:X,(permits y m b k);try discriminate.
    destruct (gaps n m (a+k) (b+k) tail) as [rest|] eqn:E;[|discriminate].
    intro H. injection H as H. subst gs. apply gap_delta.
    + apply le_bool. exact (proj1 (grant_inside _ _ _ _ X)).
    + now apply IH.
Qed.

(* The two checks for each replacement can be projected separately.
   Both operate on private values. Only a pair of successful results
   can be handed to assembly. Unlike a reload, this path also checks
   a locally equal replacement when the proposal as a whole changed. *)
Fixpoint privatePieces capacity proposed (ds:list Delta) x y live : option Text :=
  match ds with
  | []=>Some live
  | None::_=>None
  | Some (a,b,n,k)::rest=>
    let pos:=y+(a-x) in let value:=selected proposed b k in
    if pieceAllowed capacity live (Some pos) (Some n) value
    then privatePieces capacity proposed rest (a+n) (b+k) (splice live pos n value)
    else None
  end.

Lemma piece_agreement capacity old proposed allow ds : forall x y out root,
  stageRanges old proposed allow ds x y (firstn y proposed)=Some out ->
  privatePieces capacity proposed ds x y (frontier old proposed x y)=Some root ->
  root=proposed.
Proof.
  induction ds as [|[[[[a b] n] k]|] rest IH];intros x y out root;[| |discriminate].
  - cbn [stageRanges privatePieces].
    destruct (sameText _ _) as [T|];[|discriminate]. intros _ H.
    injection H as H. rewrite <-H. unfold frontier. rewrite T. apply take_drop.
  - cbn [stageRanges privatePieces].
    destruct (acceptsDelta _ _ _ _ _ _ _ _) eqn:D;[|discriminate].
    destruct (sameText _ _) as [P|];[|discriminate].
    destruct (allow a n);[|discriminate]. unfold nativeReplace.
    destruct (permits _ _ _ _),(seam old a),(seam old (a+n));try discriminate.
    unfold acceptsDelta in D. apply andb_iff in D as [C V].
    apply andb_iff in C as [X Y]. apply andb_iff in V as [R T].
    apply andb_iff in R as [L N]. apply eqb_true in T.
    intro A. rewrite (advance_kept _ _ _ _ _ _ X Y P),T,(split_order _ _ Y).
    destruct (pieceAllowed _ _ _ _ _);[|intro H;discriminate].
    rewrite (advance_write _ _ _ _ _ _ L N).
    unfold selected at 1 in P.
    rewrite P,app_assoc,<-concat_firstn,(split_order _ _ Y),<-concat_firstn in A.
    exact (IH _ _ out root A).
Qed.

Definition deltaReceipt (d:Delta) :=
  match d with Some (_,b,_,k)=>(b,k) | None=>(0,0) end.
Definition rawStage capacity old proposed gs ds
  : option (Text*Text*list (nat*nat)) :=
  if sameText old proposed then Some (old,old,[]) else
  match gs with
  | []=>None
  | [g]=>
    let p:=lo g in let z:=hi g in let value:=middleValue old proposed p z in
    match proposeOne old proposed p z with
    | None=>None
    | Some result=>
      if pieceAllowed capacity old (Some p) (Some (z-p)) value
      then Some (result,splice old p (z-p) value,[(p,length value)]) else None
    end
  | _=>
    if andb (Nat.leb (length old) capacity) (Nat.leb (length proposed) capacity) then
      match stageRanges old proposed (within gs) ds 0 0 [],
            privatePieces capacity proposed ds 0 0 old with
      | Some result,Some tree=>Some (result,tree,map deltaReceipt ds)
      | _,_=>None
      end
    else None
  end.

Definition frozenStage capacity old f proposed :=
  match readRuns (keptAt f) with
  | None=>None
  | Some runs=>
    match rawGrants old (units (basis f)) proposed (unsigned (announced f)) runs with
    | None=>None
    | Some gs=>rawStage capacity old proposed gs
                      (rawDeltas (length old) (length proposed) 0 0 runs)
    end
  end.
Definition prepareFrozen capacity reads (a:Args F_Editor_publishFrozen) :=
  let old:=units (source (contents (readSource reads (fst a)))) in
  match proposalCall reads a with
  | None=>None
  | Some (f,proposed,rich)=>
    match frozenStage capacity old f proposed with
    | None=>None
    | Some (result,_,receipts)=>
       Some (prepare result rich (reconcileRequired old result receipts))
    end
  end.
Definition commitFrozen capacity ceiling issued first last reads a :=
  finishSource ceiling issued first last (prepareFrozen capacity reads a).

Lemma single_agreement old proposed p z result :
  proposeOne old proposed p z=Some result ->
  result=proposed /\ splice old p (z-p) (middleValue old proposed p z)=proposed.
Proof.
  unfold proposeOne. destruct (Nat.ltb (length old) z) eqn:Z;[discriminate|].
  destruct (Nat.ltb (length proposed) (p+(length old-z))) eqn:T;[discriminate|].
  destruct (sameText _ _) as [L|];[|discriminate]. destruct (sameText _ _) as [R|];[|discriminate].
  destruct (within _ _ _) eqn:W;[|discriminate].
  unfold within in W. cbn [seekGrant] in W.
  destruct (passed _ _ _);[discriminate|].
  apply grant_inside in W as [_ [P _]]. cbn [hi] in P.
  apply less_true in Z,T. pose proof (split_order _ _ P) as B.
  assert (C:length old-(length old-z)=z).
  { pose proof (sub_plus (length old-z) z) as E.
    now rewrite comm,(split_order _ _ Z) in E. }
  pose proof (proposal_middle proposed p (length old-z) T) as E.
  rewrite <-L,<-R,C in E.
  unfold middleValue,splice,nativeReplace.
  destruct (permits _ _ _ _),(seam old p),(seam old (p+(z-p)));try discriminate.
  cbn [nativeCommit negb app skipn].
  replace (p-0) with p by (destruct p;reflexivity). rewrite B,<-app_assoc.
  intro H. injection H as H. split;congruence.
Qed.

(* A one-change frozen input is constructed from the original source
   and caller coordinates alone. Its independent origin list must
   produce exactly the same staging decision as publishSlice. *)
Definition encodeRun r :=
  (Offset (Origins.original r),Offset (destination r),Offset (Origins.width r)).

Definition singleDraft d p n text :=
  let old:=source (contents d) in let k:=size (spelling text) in
  frozenInput old (dataId d) (Offset (size old-n+k))
       [(Offset p,Offset n,text)] (map encodeRun (sides p n k (size old-(p+n)))).

Lemma replacement_sizes s p n v :
  permits 0 (length s) p n=true ->
  let r:=length s-(p+n) in
  p+n+r=length s /\ p+length v+r=length s-n+length v /\
  length (splice s p n v)=length s-n+length v.
Proof.
  intro P. destruct (grant_inside _ _ _ _ P) as [_ [A B]].
  pose proof (add_within _ _ _ A B) as N. intro r.
  assert (L:p+n+r=length s) by now apply split_order.
  assert (M:p+length v+r=length s-n+length v).
  { rewrite <-L,<- (assoc p n r),cancel_middle,<-!assoc,(comm r). reflexivity. }
  split;[exact L|]. split;[exact M|]. unfold splice.
  now rewrite !length_app,(keep_length s p A),(consumed s _ N),assoc.
Qed.

Lemma single_grants s p n v :
  permits 0 (length s) p n=true ->
  rawGrants s s (splice s p n v) (Some (length s-n+length v))
    (sides p n (length v) (length s-(p+n))) =
    Some (if andb (Nat.eqb n 0) (Nat.eqb (length v) 0)
          then [] else [grant p (p+n)]).
Proof.
  intro P. destruct (replacement_sizes s p n v P) as [L [M N]].
  unfold rawGrants. destruct (sameText s s);[|contradiction].
  rewrite N,self_equal. cbn beta iota.
  pose proof (slice_authority p n (length v) (length s-(p+n))) as W.
  now rewrite L,M in W.
Qed.

Lemma single_storage capacity s p n v ds :
  permits 0 (length s) p n=true -> seam s p=true -> seam s (p+n)=true ->
  let target:=splice s p n v in let z:=p+n in
  let gs:=if andb (Nat.eqb n 0) (Nat.eqb (length v) 0) then [] else [grant p z] in
  rawStage capacity s target gs ds=
  if sameText s target then Some (s,s,[])
  else if pieceAllowed capacity s (Some p) (Some n) (middleValue s target p z)
       then Some (target,target,[(p,length (middleValue s target p z))])
       else None.
Proof.
  intros P L R target z gs.
  pose proof (@exact_selection s p n v P L R) as E.
  unfold writtenSelection,staged in E. rewrite (single_grants s p n v P) in E.
  fold target gs in E. unfold rawStage. destruct (sameText s target);[reflexivity|].
  unfold gs in *. destruct (andb _ _) eqn:H;[discriminate|].
  unfold z. cbn [lo hi] in E|-*. rewrite E,sub_plus.
  destruct (grant_inside _ _ _ _ P) as [_ [A B]].
  pose proof (candidate_value s v _ _ (le_plus p n) (add_within _ _ _ A B)) as D.
  unfold target,splice.
  now rewrite D.
Qed.

(* Positive multi-range path. An input partition determines all three
   coordinate systems: old ranges, frozen destinations and the rank in
   each intermediate piece tree. Never ask the caller for the grants. *)
Definition storeReady capacity l d v r :=
  let old:=l++d++r in
  length (l++v++r)<=capacity /\ seam old (length l)=true /\
  seam old (length l+length d)=true /\ scalarInput v=true.

Lemma storage_complete capacity l d v r :
  storeReady capacity l d v r ->
  pieceAllowed capacity (l++d++r) (Some (length l)) (Some (length d)) v=true.
Proof.
  intros [A [L [R V]]].
  assert (Z:Nat.leb (length l+length d) (length (l++d++r))=true)
    by (rewrite !length_app,assoc;apply le_plus).
  assert (Y:Nat.leb (length (l++d++r)-(length l+length d-length l)+length v) capacity=true).
  { apply le_bool. rewrite sub_plus,!length_app,cancel_middle,<-assoc,(comm (length r)).
    now rewrite !length_app in A. }
  pose proof (piece_gate capacity (l++d++r) _ _ v (le_plus _ _) Z Y L R) as H.
  now rewrite sub_plus,V in H.
Qed.

Fixpoint privateReady capacity prefix p :=
  match p with
  | Tail _=>True
  | Change keep erased v rest=>
    storeReady capacity (prefix++keep) erased v (before rest) /\
    privateReady capacity (prefix++keep++v) rest
  end.
Theorem intermediate_writes capacity p : forall x prefix,
  privateReady capacity prefix p ->
  privatePieces capacity (prefix++after p) (instructions x (length prefix) p)
                x (length prefix) (prefix++before p)=Some (prefix++after p).
Proof.
  induction p as [|l d v rest IH];intros x prefix;[reflexivity|].
  intros [P N]. cbn [after before instructions privatePieces].
  rewrite sub_plus,slice_next,(app_assoc prefix l (d++before rest)),<-length_app.
  rewrite (storage_complete P),write_exact.
  specialize (IH (x+length l+length d) (prefix++l++v) N).
  rewrite <- !app_assoc,!length_app,!assoc in IH. rewrite <- !app_assoc,!length_app. exact IH.
Qed.

Lemma scoped_by_runs p : forall gs all x y,
  alignedGrants gs (instructions x y p) ->
  (forall a n, allowed a n gs -> within all a n=true) ->
  scoped (within all) x p.
Proof.
  induction p as [|l d v rest IH];intros gs all x y;[intros;exact I|].
  destruct gs as [|g tail];[intro H;inversion H|].
  cbn [instructions alignedGrants scoped]. intros [L [H R]] F. split.
  - apply F,Here. unfold owns. rewrite L,H. auto using le_n.
  - apply (IH tail all _ _ R). intros a n G. now apply F,Later.
Qed.
Lemma aligned_count gs ds : alignedGrants gs ds -> length gs=length ds.
Proof.
  revert ds. induction gs as [|g rest IH];intros [|[[[[a b] n] k]|] tail];
    try contradiction;try reflexivity.
  intros [_ [_ T]]. cbn [length]. now rewrite (IH _ T).
Qed.

(* Empty gaps emit no edit. Adjacent edits with no surviving unit in
   between share one grant. The positive family below uses the maximal
   gaps of retained runs and permits a zero-length old or new side. *)
Fixpoint separated (first:bool) p :=
  match p with
  | Tail _=>True
  | Change l d v rest=>
     (first=true \/ length l<>0) /\ (length d<>0 \/ length v<>0) /\
     separated false rest
  end.
Definition keepRun x y n tail :=
  if Nat.eqb n 0 then tail else run x y n::tail.
Fixpoint planRuns x y p :=
  match p with
  | Tail r=>keepRun x y (length r) []
  | Change l d v rest=>
     keepRun x y (length l)
       (planRuns (x+length l+length d) (y+length l+length v) rest)
  end.
Lemma actual_gap x y n k ds :
  n<>0 \/ k<>0 ->
  issueDelta x y (x+n) (y+k) ds=Some (x,y,n,k)::ds.
Proof.
  intro G. unfold issueDelta. rewrite !unchanged_length,!sub_plus.
  destruct n,k;[intuition|reflexivity|reflexivity|reflexivity].
Qed.

Lemma partition_runs p : forall n m a b x y first,
  separated first p ->
  a+length (before p)=n -> b+length (after p)=m ->
  x<=a -> y<=b -> (first=true -> x=a /\ y=b) ->
  corresponds n m x y (planRuns a b p) /\
  rawDeltas n m x y (planRuns a b p)=issueDelta x y a b (instructions a b p).
Proof.
  induction p as [r|l d v rest IH];intros n m a b x y first S N M X Y Z.
  - cbn [before after] in N,M. subst n m. cbn [planRuns instructions].
    unfold keepRun. destruct (Nat.eqb (length r) 0) eqn:R.
    + apply eqb_true in R. rewrite R,<-!plus_n_O. cbn [corresponds rawDeltas]. auto.
    + cbn [corresponds rawDeltas]. split;[auto 8 using le_n|].
      unfold issueDelta. now rewrite !self_equal.
  - cbn [before after] in N,M. rewrite !length_app,!assoc in N,M.
    destruct S as [H [D F]].
    destruct (IH n m _ _ _ _ false F N M (plus_left _ _) (plus_left _ _)
              ltac:(discriminate)) as [C T].
    rewrite (actual_gap _ _ _ D) in T.
    cbn [planRuns instructions]. unfold keepRun.
    destruct (Nat.eqb (length l) 0) eqn:E.
    + apply eqb_true in E. destruct H as [H|H];[|contradiction].
      destruct (Z H) as [-> ->].
      rewrite E,<-!plus_n_O in C,T|-*.
      unfold issueDelta. rewrite !self_equal. auto.
    + cbn [corresponds rawDeltas]. rewrite T. split;[|reflexivity].
      split;[exact X|]. split;[exact Y|].
      split;[rewrite <-N,<-(assoc (a+length l));apply plus_left|].
      split;[rewrite <-M,<-(assoc (b+length l));apply plus_left|exact C].
Qed.

Definition planReceipts p :=
  if sameText (before p) (after p) then [] else map deltaReceipt (instructions 0 0 p).

Theorem many_gaps capacity p :
  separated true p -> 2<=length (instructions 0 0 p) ->
  NativeEdit.legal (before p) 0 p ->
  (before p<>after p ->
    length (before p)<=capacity /\ length (after p)<=capacity /\ privateReady capacity [] p) ->
  let old:=before p in let proposed:=after p in let runs:=planRuns 0 0 p in
  exists gs,
    rawGrants old old proposed (Some (length proposed)) runs=Some gs /\
    rawStage capacity old proposed gs (rawDeltas (length old) (length proposed) 0 0 runs)=
      Some (proposed,proposed,planReceipts p).
Proof.
  intros P H L W. cbn zeta.
  destruct (@partition_runs p (length (before p)) (length (after p)) 0 0 0 0 true P eq_refl eq_refl (le_n _) (le_n _)
            ltac:(auto)) as [C D].
  change (rawDeltas (length (before p)) (length (after p)) 0 0 (planRuns 0 0 p)=
          instructions 0 0 p) in D.
  destruct (@valid_runs _ _ _ _ _ C) as [gs G].
  pose proof (@grants_and_deltas _ _ _ _ _ _ G) as J. rewrite D in J.
  pose proof (@aligned_count _ _ J) as Count. rewrite <-Count in H.
  pose proof (@assembled_order _ _ _ _ _ _ G) as O.
  assert (R:scoped (within gs) 0 p).
  { apply (@scoped_by_runs p gs gs 0 0 J).
    intros a n. apply (proj2 (@grant_complete gs 0 a n O)). }
  exists gs. split.
  - unfold rawGrants. destruct (sameText (before p) (before p));[|contradiction].
    now rewrite self_equal.
  - rewrite D. unfold rawStage,planReceipts.
    destruct (sameText (before p) (after p)) as [E|E];[now rewrite E|].
    destruct (W E) as [A [B K]].
    pose proof (stage_proposal p _ L R) as T.
    pose proof (@intermediate_writes capacity p 0 [] K) as V.
    cbn [length app] in V.
    destruct gs as [|g [|h tail]];try solve [inversion H;inversion H1].
    rewrite (proj1 (le_bool _ _) A),(proj1 (le_bool _ _) B). cbn [andb]. now rewrite T,V.
Qed.
