(* Lift the concrete rank surgery to lexical prefix queries. The numbers
   are occurrence labels for the proof, never a second production index.
   Equal lines in the old and inserted ranges have distinct labels. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Rendering StringEditor NativeEdit
  Rank FenceLookup RankProgram NativeRank TreeProgram Balance Bridge BuildTree
  Partitions RankSplice RowIntervals RetainedRows WeightedRows SemanticInput
  IndexedRows Prefix PrefixProgram PrefixPath.
Set Implicit Arguments.

Lemma content t v : forall i,
  rows (fst (replaceAt t i v))=writeItem (rows t) i v.
Proof.
  induction t as [|l L x r R m]; intro i;[reflexivity|].
  cbn [replaceAt rows]. destruct (Nat.eqb i (length (rows l))) eqn:E.
  - apply eqb_true in E. cbn [fst]. rewrite install_rows,E. symmetry;apply write_here.
  - destruct (Nat.ltb i _) eqn:H;cbn [fst];rewrite install_rows.
    + rewrite L,write_before;[reflexivity|now apply le_bool].
    + destruct (forward_index _ _ E H) as [d D]. rewrite R,D,write_later.
      replace (S (length (rows l))+d-length (rows l)-1) with d;[reflexivity|].
      change (d=S (length (rows l)+d)-length (rows l)-1).
      rewrite plus_n_Sm,sub_plus. now destruct d.
Qed.
Lemma unchanged t v : forall i, shape (fst (replaceAt t i v))=shape t.
Proof.
  induction t as [|l L x r R m]; intro i;[reflexivity|].
  cbn [replaceAt]. destruct (Nat.eqb _ _).
  - now destruct (equalKey _ _).
  - destruct (Nat.ltb _ _);cbn [fst];unfold install;destruct (snd _);
      cbn [shape pull]; now rewrite ?L,?R.
Qed.
Definition correct t := balanced (shape t) /\ sound t.

Definition stamps start xs := stream (fun _=>false) start (length (xs:list Atom)).
Lemma stamp_count base xs : length (stamps base xs)=length xs.
Proof.
  unfold stamps. revert base. induction xs;intro;cbn [length stream];auto.
Qed.
Lemma stamp_split xs : forall ys base,
  stamps base (xs++ys)=stamps base xs++stamps (base+length xs) ys.
Proof.
  induction xs as [|a xs IH];intros ys base;[now rewrite <-plus_n_O|].
  unfold stamps in *. cbn [app stream length]. now rewrite IH,<-plus_n_Sm.
Qed.
Lemma numbered t : forall base,
  order (number (shape t) base)=stamps base (rows t) /\
  nodes (shape t)=length (rows t) /\
  (balanced (shape t)->balanced (number (shape t) base)).
Proof.
  induction t as [|l L x r R m];intro base;[repeat split|].
  destruct (L base) as [A [B C]].
  destruct (R (S (base+nodes (shape l)))) as [D [E F]].
  cbn [shape number order rows]. rewrite A,D,size_step,length_app,<-B.
  rewrite B,E,stamp_split. cbn [stamps length stream].
  split;[reflexivity|]. split;[now rewrite <-plus_n_Sm|].
  cbn [balanced]. rewrite (proj1 (sizes _ _)),(proj1 (sizes _ _)). intuition.
  now rewrite <-B.
Qed.

Fixpoint owner (xs:list Atom) i :=
  match xs,i with
  | [],_=>atom [] None false
  | x::_,0=>x
  | _::r,S n=>owner r n
  end.
Definition decode xs (p:Item) := owner xs (fst p).
Lemma recover xs : forall base db, xs=skipn base db -> map (decode db) (stamps base xs)=xs.
Proof.
  assert (K:forall n db,owner db n=owner (skipn n db) 0).
  { induction n;intros [|a db];cbn [owner skipn];auto. }
  induction xs as [|x xs IH];intros base db E;[reflexivity|].
  cbn [stamps stream length map decode fst]. unfold decode at 1. cbn [fst].
  rewrite K,<-E. f_equal. apply IH.
  assert (H:forall n db,skipn (S n) db=skipn 1 (skipn n (db:list Atom))).
  { induction n;intros [|a tail];try reflexivity. apply IHn. }
  now rewrite H,<-E.
Qed.
Lemma decode_slice pre xs rest :
  map (decode (pre++xs++rest)) (stamps (length pre) xs)=xs.
Proof.
  pose proof (@recover (xs++rest) (length pre) (pre++xs++rest)
       (eq_sym (proj2 (keep_rows pre (xs++rest))))) as H.
  rewrite stamp_split,map_join in H.
  rewrite <-(proj1 (keep_rows (map (decode (pre++xs++rest)) (stamps (length pre) xs))
    (map (decode (pre++xs++rest)) (stamps (length pre+length xs) rest)))).
  rewrite map_length,stamp_count,H. exact (proj1 (keep_rows _ _)).
Qed.

(* The canonical observation erases memo temperature. It is a proof
   representation of a result, not an instruction to rebuild subtrees.
   See observational for arbitrary retained or populated cache slots. *)
Fixpoint observe db t :=
  match t with
  | Leaf=>Empty
  | Node l j _ r=>pull (observe db l) (owner db j) (observe db r)
  end.
Lemma observation db t :
  (balanced t -> correct (observe db t)) /\
  rows (observe db t)=map (decode db) (order t) /\
  levels (shape (observe db t))=levels t.
Proof.
  induction t as [|l [L [A B]] n b r [R [C D]]];[repeat split|].
  cbn [observe order]. split.
  - intros [U [V W]]. destruct (L U) as [H J],(R V) as [K M].
    split;[|now apply pull_correct]. cbn [shape balanced pull]. now rewrite B,D.
  - cbn [pull rows shape levels]. rewrite map_join,A,C,B,D. now split.
Qed.
Theorem observational a b : sound a -> sound b -> rows a=rows b ->
  forall n i c,fst (prefix a n i c)=fst (prefix b n i c).
Proof.
  intros A B E n i c. rewrite prefix_ok,prefix_ok;auto. now rewrite E.
Qed.
Definition indexBuild xs :=
  option_map (observe xs) (build (stamps 0 xs)).
Lemma created xs : exists t, indexBuild xs=Some t /\ correct t /\ rows t=xs.
Proof.
  destruct (built (stamps 0 xs)) as [u [E [B O]]].
  destruct (observation xs u) as [H [A _]]. exists (observe xs u).
  unfold indexBuild. rewrite E,A,O. split;[reflexivity|]. split;[auto|].
  now apply recover.
Qed.

Definition surgery limit t first count fresh :=
  match count,fresh with
  | 1,v::[]=>Some (fst (replaceAt t first v))
  | _,_=>let original:=rows t in
    option_map (observe (original++fresh))
      (replaceRows limit (number (shape t) 0) first count (stamps (length original) fresh))
  end.
Lemma reslice limit t pre old fresh post :
  correct t -> rows t=pre++old++post ->
  length (pre++old++post)<=limit -> length (pre++fresh++post)<=limit ->
  exists z, surgery limit t (length pre) (length old) fresh=Some z /\
    correct z /\ rows z=pre++fresh++post.
Proof.
  intros [B V] O T U.
  destruct (numbered t 0) as [J [_ N]]. rewrite O,stamp_split,stamp_split in J.
  set (a:=stamps 0 pre) in *. set (b:=stamps (length pre) old) in *.
  set (c:=stamps (length pre+length old) post) in *.
  set (d:=stamps (length (rows t)) fresh).
  change (order (number (shape t) 0)=a++b++c) in J.
  assert (L:length (a++b++c)<=limit) by
    (unfold a,b,c;rewrite !length_app,!stamp_count;now rewrite !length_app in T).
  assert (M:length (a++d++c)<=limit) by
    (unfold a,d,c;rewrite !length_app,!stamp_count;now rewrite !length_app in U).
  destruct (@local_replace limit _ a b d c (N B) J L M) as [u [P [X Y]]].
  set (db:=rows t++fresh).
  destruct (observation db u) as [Q [F _]].
  assert (G:map (decode db) d=fresh).
  { unfold db,d. apply recover. exact (eq_sym (proj2 (keep_rows _ _))). }
  assert (D:map (decode db) (a++b++c)=pre++old++post).
  { rewrite <-J,(proj1 (numbered t 0)),<-O. exact (decode_slice [] (rows t) fresh). }
  rewrite !map_join in D. rewrite Y,!map_join,G in F.
  assert (cut:forall (x y z w:list Atom), length x=length z -> x++y=z++w -> x=z /\ y=w).
  { intros x. induction x as [|h x IH];intros y [|j z] w H K;try discriminate;[now split|].
    injection K as K R. injection H as E. destruct (IH y z w E R) as [I A]. now rewrite K,I. }
  destruct (cut (map (decode db) a) _ pre _ ltac:(rewrite map_length;apply stamp_count) D) as [A Z].
  destruct (cut (map (decode db) b) _ old _ ltac:(rewrite map_length;apply stamp_count) Z) as [_ C].
  rewrite A,C in F. unfold a,b in P. rewrite !stamp_count in P.
  unfold surgery. unfold d in P.
  destruct old as [|x [|y old]],fresh as [|v [|w fresh]];
    try (exists (observe db u);split;[rewrite P;reflexivity|auto]).
  exists (fst (replaceAt t (length pre) v)). split;[reflexivity|].
  split;[split;[now rewrite unchanged|apply (proj1 (point_ok t V _ _))]|].
  rewrite content,O. apply write_here.
Qed.

Definition tracking classify s t :=
  correct t /\ rows t=map classify (physical s).
Definition indexed classify := applyRows surgery classify.
Theorem localUpdate classify limit t l old v r :
  tracking classify (l++old++r) t ->
  S (length (l++old++r))<=limit -> S (length (l++v++r))<=limit ->
  exists u,indexed classify limit t l old v r=Some u /\ tracking classify (l++v++r) u.
Proof.
  apply (@preserve_rows Atom Index correct rows surgery classify limit t l old v r).
  intros. now apply reslice.
Qed.

Require Import Edges FenceProgram FenceLexer.
Lemma unchanged_row x : includesCR x=false -> rowText x=x.
Proof.
  induction x as [|h x IH];[reflexivity|]. cbn [includesCR rowText].
  destruct (Nat.eqb h 13);[discriminate|]. intro H. rewrite IH;auto. now destruct x.
Qed.
Fixpoint fits limit xs :=
  match xs with
  | []=>True
  | x::tail=>includesCR x=false /\ length x<=limit /\ fits limit tail
  end.
Lemma fits_next limit xs : fits limit xs -> fits (S limit) xs.
Proof.
  induction xs;[auto|]. intros [A [B C]]. split;[exact A|split;[now apply le_S|auto]].
Qed.
Lemma rows_fit s : includesCR s=false -> forall limit, length s<=limit -> fits limit (physical s).
Proof.
  induction s as [|h s IH];intros C limit L;[repeat split;apply le_0_n|].
  cbn [includesCR] in C. destruct (Nat.eqb h 13) eqn:H;[discriminate|].
  destruct limit;[inversion L|]. specialize (IH C _ (le_S_n _ _ L)).
  rewrite physical_cons. unfold front. destruct (Nat.eqb h LF).
  - split;[reflexivity|split;[apply le_0_n|now apply fits_next]].
  - destruct (physical s) as [|x xs];[exact I|].
    destruct IH as [X [Y Z]]. split;[cbn [includesCR];now rewrite H,X|].
    split;[now apply le_n_S|now apply fits_next].
Qed.
Definition productionAtom broken limit s :=
  atom s (checkedFence (S limit) s) (broken s).
Theorem live_scan broken limit s :
  includesCR s=false -> length s<=limit ->
  map (productionAtom broken limit) (physical s)=map (tokenize broken) (physical s).
Proof.
  intros H L. pose proof (rows_fit s H L) as F.
  induction (physical s) as [|x xs IH];[reflexivity|].
  destruct F as [A [B D]].
  assert (K:Nat.leb (S limit) (length x)=false).
  { apply Restriction.less_false. now apply le_bool. }
  cbn [map]. unfold productionAtom at 1. unfold tokenize at 1. unfold checkedFence.
  rewrite K,physical_read,(unchanged_row _ A). now rewrite IH.
Qed.
Print Assumptions live_scan.

(* The accepted-call theorem is specialized here; no abstract update
   obligation remains. The initial tree is derived from the string.
   Commands can depend on the result of every preceding command. *)
Theorem source_prefix broken limit d commands :
  size (source d)<=limit -> Edges.includesCR (units (source d))=false ->
  let atoms s:=map (productionAtom broken limit) (physical s) in
  let s:=units (source (result limit d commands)) in
  exists start next,
    indexBuild (atoms (units (source d)))=Some start /\
    applyIndex indexed (productionAtom broken limit) limit d start commands=Some next /\
    sound next /\ atoms s=map (tokenize broken) (physical s) /\ rows next=atoms s /\
    floorBound (levels (shape next))<=S(S(length s)) /\
    forall stop, fst (prefix next stop 0 None)=walk (firstn stop (map (tokenize broken) (physical s))) 0 None.
Proof.
  intros L C atoms s.
  destruct (created (atoms (units (source d)))) as [start [G [T O]]].
  destruct (@after_inputs _ _ tracking indexed localUpdate (productionAtom broken limit) limit commands d start
    (conj (conj T O) (conj L C))) as [next [Q [[[B V] Y] [U K]]]].
  fold s in Y. exists start,next. split;[exact G|]. split;[exact Q|]. split;[exact V|].
  split;[apply live_scan;assumption|]. split;[exact Y|].
  split.
  - pose proof (height_bound (full_height _ B)) as H.
    rewrite external_size,(proj1 (proj2 (numbered next 0))),Y,map_length in H.
    exact (trans H (le_n_S _ _ (physical_length _))).
  - intro k. rewrite prefix_ok;[|exact V]. rewrite Y.
    unfold size in U. now rewrite (@live_scan broken limit s K U).
Qed.
Print Assumptions localUpdate.
Print Assumptions source_prefix.
