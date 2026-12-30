(* The actual influence of a replacement can begin before the selected
   owner. A previously visible, unpaired opener becomes active if any
   NEW bare row can close it, even a payload of the other fence kind.
   An earlier already paired row does not participate in this lookup. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Operations Rendering Paths Paste
               IndexedRows FenceWidth.
Set Implicit Arguments.

Definition reached candidates (r:Row) :=
  match role r,boundary (original r) with
  | ErrorRow,Some m => ahead boundary m candidates
  | _,_=>false
  end.
Fixpoint untouched candidates rows :=
  match rows with
  | []=>true
  | x::xs=>if reached candidates x then false else untouched candidates xs
  end.

Section Repair.
Variable broken:Text->bool.
Lemma survives m xs rest :
  ahead boundary m xs=false ->
  outgoingSyntax broken (Some m) xs rest=Some m.
Proof.
  induction xs as [|x xs IH];[reflexivity|].
  cbn [ahead outgoingSyntax]. unfold step. destruct (closesLine _ _ _) eqn:C;
    [discriminate|]. exact IH.
Qed.

(* A prefix ending outside any old pair can be reused precisely up to
   the first newly eligible orphan. The suffix is shared verbatim. *)
Theorem prefix_closed old new tail pre : forall state,
  outgoingSyntax broken state pre (old++tail)=None ->
  untouched new (leading broken state pre (old++tail))=true ->
  Unchanged broken state pre (old++tail) (new++tail).
Proof.
  induction pre as [|x xs IH]; intros st O U;[constructor|].
  cbn [outgoingSyntax] in O. cbn [leading] in U.
  destruct (step boundary broken st x (xs++old++tail)) as [r next] eqn:T.
  cbn [untouched snd] in U,O.
  destruct (reached new (row x r)) eqn:C;[discriminate|].
  constructor.
  2: { rewrite T. now apply IH. }
  destruct st as [m|];[reflexivity|].
  unfold step in T|-*. destruct (boundary x) as [m|] eqn:X;[|reflexivity].
  rewrite (lookahead_tail m xs) in T|-*. rewrite (lookahead_tail m xs).
  destruct (ahead boundary m xs) eqn:A;[reflexivity|].
  cbn [orb] in T|-*. destruct (ahead boundary m (old++tail)) eqn:L.
  - injection T as R N. subst next. rewrite (survives m xs (old++tail) A) in O. discriminate.
  - injection T as R N. subst r. unfold reached in C. cbn [role original] in C.
    rewrite X in C. rewrite lookahead_tail in L. rewrite lookahead_tail,C.
    now destruct (ahead boundary m old), (ahead boundary m tail).
Qed.

Theorem outside_identical old new tail pre :
  outgoingSyntax broken None pre (old++tail)=None ->
  untouched new (leading broken None pre (old++tail))=true ->
  repair broken pre old new tail =
    scan boundary broken None (pre++new++tail).
Proof.
  intros O U. apply bounded_paste. now apply prefix_closed.
Qed.

Theorem newly_exposed x xs old new tail m :
  boundary x=Some m -> ahead boundary m (xs++old++tail)=false ->
  reached new (row x ErrorRow)=true ->
  step boundary broken None x (xs++old++tail)=(ErrorRow,None) /\
  step boundary broken None x (xs++new++tail)=(Opening,Some m).
Proof.
  intros B A R. unfold reached in R. cbn [role original] in R. rewrite B in R.
  unfold step. rewrite B,A, !lookahead_tail,R. now destruct (ahead boundary m xs).
Qed.
End Repair.

(* The two independent maxima suffice, with no repeated suffix search.
   Maxima include the projected OUTER closer when the owner widened. *)
Definition exactReach (widths:Widths) (r:Row) :=
  match role r,boundary (original r) with
  | ErrorRow, Some m=>found m widths
  | _,_=>false
  end.
Theorem lookup_reached broken rows r :
  exactReach (maxima (map (tokenize broken) rows)) r = reached rows r.
Proof.
  unfold exactReach,reached. destruct (role r), (boundary (original r));
    try reflexivity;apply lookup_correct.
Qed.

(* If the prefix is unpaired with the complete old text, all old
   resident rows in the interior can be ignored when discovering new
   dependencies. Only new rows can make the previously false test true. *)
Lemma none_both m x y :
  ahead boundary m (x++y)=false ->
  ahead boundary m x=false /\ ahead boundary m y=false.
Proof.
  rewrite lookahead_tail. destruct (ahead _ _ x),(ahead _ _ y);cbn;intuition discriminate.
Qed.
Theorem only_changes m a b c d l old r inserted :
  ahead boundary m (a++l++old++r++b)=false ->
  ahead boundary m (c++l++inserted++r++d)=ahead boundary m (c++inserted++d).
Proof.
  intro N. apply none_both in N. destruct N as [_ R].
  apply none_both in R. destruct R as [L R]. apply none_both in R. destruct R as [_ R].
  apply none_both in R. destruct R as [E _]. now rewrite !lookahead_tail,L,E.
Qed.
Print Assumptions outside_identical.
Print Assumptions newly_exposed.
Print Assumptions only_changes.

(* The table classifier and the downstream block reader need an explicit
   synchronization point. The parser-only separator never belongs to
   either the physical source or the following row. The downstream
   consumer may otherwise treat all nonempty rows as table cells. *)
Definition separate (suffix:list Text) :=
  match suffix with []=>[] | []::_=>suffix | _=>[]::suffix end.
Fixpoint consumeCells (input:list Text) :=
  match input with
  | [] => ([],[])
  | []::xs => ([],xs)
  | line::xs => let '(table,rest):=consumeCells xs in (line::table,rest)
  end.
Definition afterSeparator (suffix:list Text) :=
  match suffix with []::more=>more | _=>suffix end.
Fixpoint InTable (row:Text) rows :=
  match rows with []=>False | x::xs=>x=row \/ InTable row xs end.
Theorem isolate_cells table suffix :
  (forall row, InTable row table -> row<>[]) ->
  consumeCells (table++separate suffix)=(table,afterSeparator suffix).
Proof.
  induction table as [|row rows IH];intro N.
  - now destruct suffix as [|[|ch l] more].
  - specialize (IH (fun x R=>N x (or_intror R))).
    destruct row as [|c line];[exfalso;exact (N [] (or_introl eq_refl) eq_refl)|].
    cbn [app consumeCells]. now rewrite IH.
Qed.
Print Assumptions isolate_cells.

Require Import DependencyProgram Rank StringEditor NativeEdit Balance Bridge
               FenceLookup RankProgram NativeRank RowIntervals SourceRows.

(* The implementation visits the edited rows once from left to right.
   No full-text traversal or assumption about the other lane is needed. *)
Fixpoint collect w xs :=
  match xs with []=>w | line::rest=>collect (register w (boundary line)) rest end.
Lemma register_add w m : register w m=IndexedRows.add m w.
Proof.
  destruct m as [[k n b]|];[|reflexivity].
  unfold register, IndexedRows.add. cbn [bare tilde].
  destruct b,k;try reflexivity;now rewrite commute.
Qed.
Theorem observed_widths m rows : forall w,
  found m (collect w rows)=orb (found m w) (ahead boundary m rows).
Proof.
  induction rows as [|x xs IH];intro w.
  - cbn [collect ahead]. now destruct (found _ _).
  - cbn [collect ahead]. rewrite IH,register_add,add_correct.
    unfold closesLine. destruct (boundary x) as [t|];
    [now destruct (EditRender.closes m t), (found m w)|reflexivity].
Qed.
Definition singleton limit (r:Row) :=
  match role r,boundary (original r) with
  | ErrorRow,Some m=>if tilde m then (limit,level m) else (level m,limit)
  | _,_=>(limit,limit)
  end.
Definition below limit (w:Widths) := fst w < limit /\ snd w < limit.
Lemma absent limit w : w<limit -> threshold limit limit w=false.
Proof.
  intro H. apply le_bool in H.
  unfold threshold, openerHere, Nat.ltb. rewrite H.
  destruct (Nat.leb limit w) eqn:L.
  - apply le_bool in L,H. exfalso. exact (no_cycle (trans H L)).
  - now destruct (Nat.leb 3 w).
Qed.
Lemma enough limit width m :
  width<limit -> threshold limit (level m) width = closerHere width (level m).
Proof.
  intro H. unfold threshold,openerHere,closerHere,Nat.ltb. rewrite (proj1 (le_bool _ _) H).
  destruct (Nat.leb 3 width) eqn:T;[reflexivity|].
  cbn [andb]. destruct (Nat.leb (level m) width) eqn:U;[|reflexivity].
  assert (A:Nat.leb 3 (level m)=true) by reflexivity.
  rewrite (leb_chain _ _ _ A U) in T. discriminate.
Qed.
Lemma row_condition limit w r : below limit w ->
  canReach limit (singleton limit r) w = exactReach w r.
Proof.
  intros [A B]. unfold canReach,singleton,exactReach.
  destruct (role r), (boundary (original r)) as [m|];
    try (cbn [fst snd];now rewrite (absent A),(absent B)).
  unfold found,lane. destruct (tilde m); cbn [fst snd].
  - rewrite (absent A). now rewrite enough.
  - rewrite (absent B). rewrite enough by assumption.
    now destruct (closerHere _ _).
Qed.

Definition pull (a b:Widths) :=
  (shortestOpener (fst a) (fst b),shortestOpener (snd a) (snd b)).
Lemma threshold_union limit a b width :
  threshold limit (shortestOpener a b) width =
  orb (threshold limit a width) (threshold limit b width).
Proof.
  unfold threshold. rewrite opener_pruning. now destruct (andb (Nat.leb 3 width) (Nat.ltb width limit)).
Qed.
Lemma pull_right limit w a b :
  canReach limit (pull a b) w=orb (canReach limit a w) (canReach limit b w).
Proof.
  unfold canReach,pull. cbn [fst snd]. rewrite !threshold_union.
  now destruct (threshold _ (fst a) _), (threshold _ (snd a) _), (threshold _ (fst b) _).
Qed.
Definition candidate limit inserted row :=
  canReach limit (singleton limit row) (collect (0,0) inserted).
Lemma candidate_exact limit inserted r : below limit (collect (0,0) inserted) ->
  candidate limit inserted r=reached inserted r.
Proof.
  intro H. unfold candidate. rewrite row_condition by assumption.
  unfold reached,exactReach. destruct (role r), (boundary (original r)) as [m|];try reflexivity.
  rewrite observed_widths. unfold found,lane,closerHere. destruct (tilde m);reflexivity.
Qed.
Lemma exact_flags limit added rows : below limit (collect (0,0) added) ->
  map (candidate limit added) rows=map (reached added) rows.
Proof. intro H. induction rows;[reflexivity|]. cbn [map]. now rewrite candidate_exact,IHrows. Qed.
Definition rootOf limit := fold_right (fun r rest=>pull (singleton limit r) rest) (limit,limit).
Theorem entire_subtree limit added rows :
  below limit (collect (0,0) added) ->
  canReach limit (rootOf limit rows) (collect (0,0) added)=negb (untouched added rows).
Proof.
  intro H. unfold rootOf. induction rows as [|x xs IH].
  - cbn [fold_right untouched negb]. unfold canReach. cbn [fst snd].
    destruct H as [A B]. now rewrite (absent A),(absent B).
  - cbn [fold_right untouched]. rewrite pull_right,IH.
    fold (candidate limit added x). rewrite candidate_exact by assumption.
    now destruct (reached _ _).
Qed.
Definition firstChange base xs added :=
  match locateFlags (map (reached added) xs) base 0 with
  | None=>untouched added xs=true
  | Some n=>exists l x r, xs=l++x::r /\ n=base+length l /\
                         untouched added l=true /\ reached added x=true
  end.
Lemma first_exact xs added : forall base, firstChange base xs added.
Proof.
  unfold firstChange. induction xs as [|x xs IH];intro base;[reflexivity|].
  cbn [map locateFlags]. destruct (reached added x) eqn:H.
  - exists [],x,xs. cbn [length app]. rewrite <-plus_n_O. auto.
  - specialize (IH (S base)). cbn [andb]. destruct (locateFlags _ _ _) as [n|].
    + destruct IH as [pre [y [post [A [B [C D]]]]]].
      exists (x::pre),y,post. cbn [length app untouched]. rewrite H,A,<-plus_n_Sm. auto.
    + cbn [untouched]. now rewrite H.
Qed.

Definition earlier stop hit :=
  match hit with Some i=>if Nat.ltb i stop then hit else None | None=>None end.
Lemma low_limit (v:list bool) base i :
  locateFlags v base 0=Some i -> base<=i /\ i<base+length v.
Proof.
  revert base. induction v as [|b v IH];intros base H;[discriminate|].
  cbn [locateFlags] in H. destruct b.
  - injection H as H. subst. cbn [length]. rewrite <-plus_n_Sm. split;
      [constructor|apply le_n_S,plus_left].
  - destruct (IH (S base) H) as [A B]. cbn [length].
    rewrite <-plus_n_Sm. exact (conj (trans (le_S _ _ (le_n _)) A) B).
Qed.
Lemma search_prefix pre suffix :
  earlier (length pre) (locateFlags (pre++suffix) 0 0)=locateFlags pre 0 0.
Proof.
  rewrite locate_app. unfold earlier.
  destruct (locateFlags pre 0 0) as [n|] eqn:P.
  - pose proof (proj1 (le_bool _ _) (proj2 (@low_limit _ _ _ P))) as L. unfold Nat.ltb. cbn [Nat.add] in L. now rewrite L.
  - destruct (locateFlags suffix _ _) as [n|] eqn:S;[|reflexivity].
    destruct (Nat.ltb _ _) eqn:L;[|reflexivity]. apply le_bool in L.
    exfalso. exact (no_cycle (trans L (proj1 (@low_limit _ _ _ S)))).
Qed.
Theorem first_dependency limit inserted pre suffix t size :
  below limit (collect (0,0) inserted) -> balanced t -> nodes t<=S size ->
  flags t=map (candidate limit inserted) (pre++suffix) ->
  let result:=earlier (length pre) (nativeSearch t 0 0) in
  (match result with
   | None=>untouched inserted pre=true
   | Some n=>exists lhs x rhs, pre=lhs++x::rhs /\ n=length lhs /\
                       untouched inserted lhs=true /\ reached inserted x=true
   end) /\
   floorBound (levels t)<=S(S size) /\ visits t 0 0<=four (levels t).
Proof.
  intros W B N F. cbn zeta. split.
  - rewrite ordered_lookup,linear_flags,F,exact_flags,map_join by assumption.
    pose proof (search_prefix (map (reached inserted) pre) (map (reached inserted) suffix)) as P.
    rewrite map_length in P. rewrite P. exact (first_exact pre inserted 0).
  - split.
    + pose proof (height_bound (full_height t B)) as L. rewrite external_size in L.
      exact (trans L (le_n_S _ _ N)).
    + eapply trans;[exact (total_cost t 0 0 (Some 0) eq_refl)|].
      pose proof (search_cost (number t 0) (Some 0)) as C.
      now rewrite (proj1 (sizes t 0)) in C.
Qed.
Print Assumptions entire_subtree.
Print Assumptions first_dependency.

Require Import CommandProgram Commands Native.
(* Physical lines newly exposed on either side have to be parsed.
   None of those reads permit changing one more code unit. *)
Theorem wider_analysis limit prefix extendedLeft leftPart removed payload rightPart extendedRight tail :
  let l := prefix ++ extendedLeft ++ leftPart in
  let r := rightPart ++ extendedRight ++ tail in
  let source:=l++removed++r in
  let result:=l++payload++r in
  let local:=parseWindow extendedLeft leftPart payload rightPart extendedRight in
  length source<=limit -> length result<=limit ->
  seam source (length l)=true -> seam source (length l+length removed)=true ->
  publishPayload limit source (length l) (length l+length removed) payload=Some result /\
  result=prefix++local++tail /\
  firstn (length l) result=l /\ skipn (length l+length payload) result=r.
Proof.
  intros l r source result local S T A B.
  split;[exact (@full_intent limit l removed r payload S T A B)|].
  unfold result. split.
  - unfold local,parseWindow,l,r. now rewrite <- !app_assoc.
  - split;[apply keep_prefix|]. rewrite <-length_app,app_assoc. apply drop_prefix.
Qed.
Print Assumptions wider_analysis.
