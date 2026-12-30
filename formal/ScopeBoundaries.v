(* The last coordinate in ScopeNative.Unit is absolute and inclusive.
   After a splice, the unchanged suffix's dependency endpoints must be
   translated to its new rank. Equal source spelling alone does not imply
   equal parser observations: any changed evidence belongs in the edit. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering Rank Balance FenceLookup
               ScopeProgram ScopeNative Scopes.
Set Implicit Arguments.

Definition run i := sweep i 0 false [].
Definition masks := map (@snd Unit bool).
Definition moveEnd old new n :=
  if Nat.eqb n 0 then 0 else new+(n-old).
Definition moveUnit old new u :=
  unitOf (raw u) (code u) (grid u) (structuralFault u) (inlineFault u)
         (moveEnd old new (last u)).
Definition moveRows old new := map (moveUnit old new).
Definition moveResult old new (p:Unit*bool) := (moveUnit old new (fst p),snd p).
Definition moveOutput old new := map (moveResult old new).

Lemma distribute {A B} (f:A->B) l r :
  map f (l++r)=map f l++map f r.
Proof. induction l;[reflexivity|]. cbn [map app]. now rewrite IHl. Qed.
Lemma append_nil {A} (xs:list A) : xs++[]=xs.
Proof. induction xs;cbn;congruence. Qed.
Lemma map_length {A B} (f:A->B) xs : length (map f xs)=length xs.
Proof. induction xs;cbn;congruence. Qed.
Lemma move_masks old new xs : masks (moveOutput old new xs)=masks xs.
Proof. unfold masks,moveOutput. induction xs;cbn;congruence. Qed.
Lemma move_pieces old new xs :
  protectAll (moveOutput old new xs)=protectAll xs.
Proof.
  unfold protectAll,moveOutput. induction xs as [|[u b] xs IH];[reflexivity|].
  cbn [map moveResult fst snd]. rewrite IH. now destruct u.
Qed.
Lemma move_group old new f xs :
  map (fun a=>(a,output f a)) (moveRows old new xs)=
  moveOutput old new (map (fun a=>(a,output f a)) xs).
Proof.
  unfold moveRows,moveOutput. induction xs as [|u xs IH];[reflexivity|].
  cbn [map]. rewrite IH. now destruct u.
Qed.

(* Every decision uses 'rightmost <= current'. Endpoints preceding
   the segment and the sentinel zero have the same effect at every
   rank in it. No assumption that endpoints lie inside the document. *)
Definition equivalent old new d a b :=
  forall k, Nat.leb a (old+(d+k))=Nat.leb b (new+(d+k)).
Lemma cancel_prefix x a b :
  Nat.leb (x+a) (x+b)=Nat.leb a b.
Proof. induction x;[reflexivity|exact IHx]. Qed.
Lemma before_limit x n k :
  Nat.leb n (x+k)=Nat.leb (n-x) k.
Proof.
  revert n. induction x;intros [|n];try reflexivity. exact (IHx n).
Qed.
Lemma move_equiv old new d n :
  equivalent old new d n (moveEnd old new n).
Proof.
  intro k. unfold moveEnd. destruct n;[reflexivity|].
  cbn [Nat.eqb]. rewrite cancel_prefix. apply before_limit.
Qed.
Lemma zero_equiv old new d : equivalent old new d 0 0.
Proof. intro k. reflexivity. Qed.
Lemma next_equiv old new d a b :
  equivalent old new d a b -> equivalent old new (S d) a b.
Proof.
  intros E k. specialize (E (S k)). now rewrite <-plus_n_Sm in E.
Qed.
Lemma max_test a b k :
  Nat.leb (Nat.max a b) k=andb (Nat.leb a k) (Nat.leb b k).
Proof.
  destruct (Nat.leb (Nat.max a b) k) eqn:L.
  - apply le_bool in L.
    rewrite (proj1 (le_bool _ _) (trans (max_l a b) L)),
            (proj1 (le_bool _ _) (trans (max_r a b) L)). reflexivity.
  - destruct (Nat.leb a k) eqn:A,(Nat.leb b k) eqn:B;try reflexivity.
    apply le_bool in A,B. rewrite (proj1 (le_bool _ _) (max_up A B)) in L. discriminate.
Qed.
Lemma reach_equiv old new d a b n :
  equivalent old new d a b ->
  equivalent old new d (reach a n) (reach b (moveEnd old new n)).
Proof.
  intros E k. rewrite !increasing,!max_test,E,(@move_equiv old new d n k). reflexivity.
Qed.
Lemma decision old new d a b u us :
  equivalent old new d a b ->
  stopAt (old+d) a u us=stopAt (new+d) b (moveUnit old new u) (moveRows old new us).
Proof.
  intro H. pose proof (reach_equiv (last u) H 0) as K. rewrite <-plus_n_O in K.
  unfold stopAt,cut. change (last (moveUnit old new u)) with (moveEnd old new (last u)).
  rewrite K. destruct us;reflexivity.
Qed.
Theorem relocated_sweep old new xs : forall d a b f p,
  equivalent old new d a b ->
  sweep (new+d) b f (moveRows old new p) (moveRows old new xs)=
    moveOutput old new (sweep (old+d) a f p xs).
Proof.
  induction xs as [|u us IH];intros d a b f p E;[reflexivity|].
  change (moveRows old new (u::us)) with (moveUnit old new u::moveRows old new us).
  cbn [sweep]. rewrite <- (decision u us E).
  change (damaged (moveUnit old new u)) with (damaged u).
  change [moveUnit old new u] with (moveRows old new [u]).
  unfold moveRows at 1 2. rewrite <-distribute.
  rewrite !plus_n_Sm. destruct (stopAt _ _ _ _).
  - change (sweep (new+S d) 0 false [] (moveRows old new us)) with (sweep (new+S d) 0 false (moveRows old new []) (moveRows old new us)).
    fold (moveRows old new (p++[u])). rewrite (IH (S d) 0 0 false [] (zero_equiv _ _ _)).
    rewrite (move_group old new (orb f (damaged u)) (p++[u])).
    unfold moveOutput. now rewrite <-distribute.
  - unfold moveRows at 1 2. rewrite <-distribute.
    exact (IH (S d) _ _ _ (p++[u]) (next_equiv (reach_equiv (last u) E))).
Qed.
Corollary translated_run old new xs :
  run new (moveRows old new xs)=moveOutput old new (run old xs).
Proof.
  pose proof (@relocated_sweep old new xs 0 0 0 false [] (zero_equiv _ _ _)) as R.
  rewrite <-!plus_n_O in R. exact R.
Qed.
Print Assumptions relocated_sweep.

(* A cut is legal on either side of a cell or opaque unit. Proof uses
   the real running bound, even when the pending group is already
   damaged, ends just before a barrier, and points past the next one. *)
Fixpoint sealed (xs:list Unit) :=
  match xs with []=>true | x::rest=>
    match rest with []=>isolated x | _=>sealed rest end
  end.
Lemma advance_length i xs : advance i xs=i+length xs.
Proof.
  revert i. induction xs;intro i;cbn [advance length];[now rewrite <-plus_n_O|].
  rewrite IHxs,<-plus_n_Sm. reflexivity.
Qed.
Lemma split_last x rest i b :
  isolated x=true \/ edge rest=true -> stopAt i b x rest=true.
Proof. intros [H|H];unfold stopAt,cut;rewrite H;now destruct (edge rest). Qed.
Lemma split_sweep xs : forall ys i b f p,
  xs<>[] -> sealed xs=true \/ edge ys=true ->
  sweep i b f p (xs++ys)=sweep i b f p xs ++ run (advance i xs) ys.
Proof.
  induction xs as [|x tail IH];intros ys i b f p H C;[contradiction|].
  destruct tail as [|y tail].
  - change (isolated x=true \/ edge ys=true) in C.
    cbn [app sweep advance]. rewrite (split_last x ys i b C).
    change (stopAt i b x []) with true. cbn [sweep]. now rewrite append_nil.
  - set (rest:=y::tail) in *.
    change (sealed rest=true \/ edge ys=true) in C.
    assert (D:stopAt i b x (rest++ys)=stopAt i b x rest) by reflexivity.
    assert (R:rest<>[]) by discriminate. clearbody rest.
    cbn [app sweep advance]. rewrite D. clear D.
    destruct (stopAt _ _ _ _) eqn:D.
    + rewrite (IH ys (S i) 0 false [] R C).
      now rewrite app_assoc.
    + exact (IH ys _ _ _ _ R C).
Qed.
Theorem split_run i xs ys :
  sealed xs=true \/ edge ys=true ->
  run i (xs++ys) = run i xs ++ run (i+length xs) ys.
Proof.
  intro H. destruct xs as [|x xs];[now rewrite <-plus_n_O|].
  unfold run at 1. rewrite split_sweep by (auto;discriminate).
  now rewrite advance_length.
Qed.
Lemma moves_edge a b xs : edge (moveRows a b xs)=edge xs.
Proof. now destruct xs. Qed.
Lemma independent_window prefix middle suffix :
  sealed prefix=true -> edge suffix=true ->
  parseUnits (prefix++middle++suffix)=
    parseUnits prefix++run (length prefix) middle++run (length prefix+length middle) suffix.
Proof.
  intros L R. unfold parseUnits. fold (run 0).
  rewrite (split_run 0 prefix _ (or_introl L)),(split_run _ middle suffix (or_intror R)).
  reflexivity.
Qed.
Definition outer i xs := protectAll (run i xs).
Theorem arbitrary_window prefix old new suffix :
  sealed prefix=true -> edge suffix=true ->
  let a:=length prefix+length old in
  let b:=length prefix+length new in
  let left:=parseUnits prefix in
  let right:=run a suffix in
  parseUnits (prefix++old++suffix)=left++run (length prefix) old++right /\
  parseUnits (prefix++new++moveRows a b suffix)=
     left++run (length prefix) new++moveOutput a b right /\
  masks (moveOutput a b right)=masks right /\
  protectAll (moveOutput a b right)=protectAll right.
Proof.
  intros L R a b left right.
  rewrite !independent_window by (auto;now rewrite moves_edge).
  fold a b. rewrite translated_run,move_masks,move_pieces. repeat split.
Qed.
Print Assumptions arbitrary_window.

(* No premises on either edited span. Find the last untouched barrier
   before the splice and the first one after it. When a deletion removes
   the LAST intervening barrier, both ordinary wings must be reconsidered. *)
Fixpoint beforeRegion (xs:list Unit) : list Unit * list Unit :=
  match xs with
  | []=>([],[])
  | x::rest=>
    let '(outside,inside):=beforeRegion rest in
    match outside with
    | []=>if isolated x then ([x],inside) else ([],x::inside)
    | _=>(x::outside,inside)
    end
  end.
Fixpoint afterRegion (xs:list Unit) : list Unit * list Unit :=
  match xs with
  | []=>([],[])
  | x::rest=>if isolated x then ([],xs)
      else let '(inside,outside):=afterRegion rest in (x::inside,outside)
  end.
Fixpoint ordinary (xs:list Unit) :=
  match xs with []=>True | x::rest=>isolated x=false /\ ordinary rest end.
Theorem before_exact xs :
  let '(front,wing):=beforeRegion xs in
  xs=front++wing /\ sealed front=true /\ ordinary wing.
Proof.
  induction xs as [|x xs IH];[repeat split|].
  cbn [beforeRegion]. destruct (beforeRegion xs) as [[|y ys] w].
  - destruct IH as [-> [_ W]]. destruct (isolated x) eqn:E;cbn [app sealed ordinary];auto.
  - destruct IH as [-> [S W]]. split;[reflexivity|]. split;[exact S|exact W].
Qed.
Theorem after_exact xs :
  let '(wing,back):=afterRegion xs in
  xs=wing++back /\ edge back=true /\ ordinary wing.
Proof.
  induction xs as [|x xs IH];[repeat split|].
  cbn [afterRegion]. destruct (isolated x) eqn:E.
  - cbn [edge app ordinary]. auto.
  - destruct (afterRegion xs) as [w q]. destruct IH as [-> [G W]].
    cbn [app ordinary]. auto.
Qed.

Lemma translated_after old new d xs :
  run (new+d) (moveRows old new xs)=moveOutput old new (run (old+d) xs).
Proof.
  exact (@relocated_sweep old new xs d 0 0 false [] (zero_equiv _ _ _)).
Qed.
Lemma lengths (prefix middle wing tail:list Unit) :
  length prefix+length (middle++wing++tail)=length (prefix++middle)+length wing+length tail.
Proof. rewrite !length_app;now rewrite !StringEditor.assoc. Qed.

(* Apply the edit in global coordinates. Both new and old intervals
   include ordinary wings, but those wings are read-only. The suffix
   retains its content and flags, not the absolute ranks of its spans. *)
Theorem arbitrary_splice prefix removed inserted suffix :
  let '(front,wingL):=beforeRegion prefix in
  let '(wingR,back):=afterRegion suffix in
  let from:=length prefix+length removed in
  let dest:=length prefix+length inserted in
  let old:=wingL++removed++wingR in
  let fresh:=wingL++inserted++moveRows from dest wingR in
  let keep:=run (from+length wingR) back in
  ordinary wingL /\ ordinary wingR /\
  parseUnits (prefix++removed++suffix) =
     parseUnits front++run (length front) old++keep /\
  parseUnits (prefix++inserted++moveRows from dest suffix) =
     parseUnits front++run (length front) fresh++moveOutput from dest keep /\
  masks (moveOutput from dest keep)=masks keep /\
  protectAll (moveOutput from dest keep)=protectAll keep.
Proof.
  pose proof (before_exact prefix) as P. pose proof (after_exact suffix) as S.
  destruct (beforeRegion prefix) as [front l]. destruct (afterRegion suffix) as [r back].
  destruct P as [-> [B L]]. destruct S as [-> [E R]].
  intros from dest old fresh keep.
  split;[assumption|]. split;[assumption|].
  split.
  - rewrite <-app_assoc,(app_assoc removed r back),(app_assoc l (removed++r) back).
    rewrite independent_window by assumption. unfold old,keep,from.
    now rewrite lengths.
  - split;[|split;[apply move_masks|apply move_pieces]].
    rewrite <-app_assoc. unfold moveRows at 1. rewrite distribute. fold (moveRows from dest).
    rewrite (app_assoc inserted), (app_assoc l).
    rewrite independent_window by (auto;now rewrite moves_edge).
    unfold fresh,keep. rewrite lengths.
    unfold moveRows at 2. rewrite map_length. fold dest.
    now rewrite translated_after.
Qed.
Print Assumptions arbitrary_splice.

Lemma mapped_spelling old new rows :
  flat_map raw (moveRows old new rows)=flat_map raw rows.
Proof. unfold moveRows. induction rows;cbn;congruence. Qed.
Lemma flat_join {A B} (f:A->list B) xs ys :
  flat_map f (xs++ys)=flat_map f xs++flat_map f ys.
Proof. induction xs;[reflexivity|]. cbn [app flat_map]. now rewrite IHxs,app_assoc. Qed.
Theorem exact_write prefix removed inserted suffix :
  let from:=length prefix+length removed in
  let dest:=length prefix+length inserted in
  let rawBefore:=flat_map raw (prefix++removed++suffix) in
  let next:=parseUnits (prefix++inserted++moveRows from dest suffix) in
  let start:=length (flat_map raw prefix) in
  let count:=length (flat_map raw removed) in
  let input:=flat_map raw inserted in
  flat_map spelling (protectAll next)=splice rawBefore start count input /\
  splice (flat_map spelling (protectAll next)) start (length input) (flat_map raw removed)=rawBefore.
Proof.
  cbn zeta. rewrite every_overlay,!flat_join,mapped_spelling,!write_exact. now split.
Qed.
Print Assumptions exact_write.

(* Extract barrier occurrences from a whole frame, preserving duplicates.
   There is no predicate on how many cells or opaque units are present. *)
Fixpoint barriers xs :=
  match xs with
  | []=>[]
  | u::us=>if isolated u then u::barriers us else barriers us
  end.
Fixpoint published (frame:list (Unit*bool)) :=
  match frame with
  | []=>[]
  | (u,d)::rest=>if isolated u then (u,d)::published rest else published rest
  end.
Lemma ordinary_join l r :
  ordinary l -> ordinary r -> ordinary (l++r).
Proof.
  induction l;intros P Q;[exact Q|]. cbn [app ordinary].
  destruct P. split;[assumption|now apply IHl].
Qed.
Lemma drop_plain xs d tail : ordinary xs ->
  published (map (fun u=>(u,output d u)) xs++tail)=published tail.
Proof.
  induction xs as [|x xs IH];intro H;[reflexivity|]. destruct H as [A B].
  cbn [map app published]. rewrite A. now apply IH.
Qed.
Lemma isolated_occurrences xs : forall i bound f p,
  ordinary p ->
  (edge xs=true -> p=[] /\ f=false /\ bound=0) ->
  published (sweep i bound f p xs)=map solo (barriers xs).
Proof.
  induction xs as [|x xs IH];intros i b f p P H;[reflexivity|].
  cbn [barriers]. destruct (isolated x) eqn:E.
  - destruct (H E) as [-> [-> ->]]. rewrite only_one by assumption.
    cbn [map published solo]. rewrite E. f_equal. apply IH;auto;exact I.
  - assert (K:ordinary (p++[x])) by (apply ordinary_join;[assumption|now split]).
    cbn [sweep]. destruct (stopAt _ _ _ _) eqn:T.
    + rewrite drop_plain by exact K. apply IH;auto;exact I.
    + apply IH;[exact K|]. intro Z. unfold stopAt,cut in T. rewrite Z in T. discriminate.
Qed.
Definition localVote u :=
  andb (andb (negb (code u)) (orb (structuralFault u) (inlineFault u)))
       (negb (Nat.eqb (length (raw u)) 0)).
Lemma solo_value u : solo u=(u,localVote u).
Proof.
  unfold solo,output,damaged,report,literal,localVote.
  destruct (code u),(structuralFault u),(inlineFault u);reflexivity.
Qed.
Theorem all_barriers xs :
  published (parseUnits xs)=map (fun u=>(u,localVote u)) (barriers xs).
Proof.
  unfold parseUnits. rewrite isolated_occurrences by (auto;exact I).
  induction (barriers xs);[reflexivity|]. cbn [map]. now rewrite solo_value,IHl.
Qed.
Theorem table_vote s structural inline through :
  localVote (unitOf s false true structural inline through)=true <->
   s<>[] /\ (structural=true \/ inline=true).
Proof. destruct s,structural,inline;cbn;intuition discriminate. Qed.
Theorem code_vote s cell structural inline through :
  localVote (unitOf s true cell structural inline through)=false.
Proof. reflexivity. Qed.
Print Assumptions all_barriers.

(* Any nonempty sequence of barriers can change its size, raw spelling,
   and each independent error bit. The neighbouring ordinary components
   do not need invalidating in this case, even when they cross the old
   range in raw syntax. Removing the final barrier uses arbitrary_splice. *)
Inductive barriersOnly : list Unit -> Prop :=
  | Zero : barriersOnly []
  | More u rest : isolated u=true -> barriersOnly rest -> barriersOnly (u::rest).
Lemma just_barriers i xs : barriersOnly xs -> run i xs=map solo xs.
Proof.
  intro H. unfold run. revert i. induction H;intro i;[reflexivity|].
  rewrite only_one by assumption. now rewrite IHbarriersOnly.
Qed.
Lemma sealed_group xs : barriersOnly xs -> edge xs=true /\ sealed xs=true.
Proof.
  intro H. induction H;[now split|].
  split;[exact H|]. destruct rest;[exact H|exact (proj2 IHbarriersOnly)].
Qed.
Theorem protected_strip prefix fields suffix :
  barriersOnly fields -> fields<>[] ->
  parseUnits (prefix++fields++suffix) =
  parseUnits prefix++map solo fields++run (length prefix+length fields) suffix.
Proof.
  intros F N. destruct (sealed_group F) as [E S].
  assert (K:edge (fields++suffix)=true) by (now destruct fields).
  unfold parseUnits. fold (run 0). rewrite (split_run 0 prefix _ (or_intror K)).
  rewrite (split_run _ fields _ (or_introl S)),(@just_barriers _ fields F). reflexivity.
Qed.
Theorem replace_strip prefix old new suffix :
  barriersOnly old -> old<>[] -> barriersOnly new -> new<>[] ->
  let a:=length prefix+length old in let b:=length prefix+length new in
  let left:=masks (parseUnits prefix) in let right:=masks (run a suffix) in
  masks (parseUnits (prefix++old++suffix))=left++map localVote old++right /\
  masks (parseUnits (prefix++new++moveRows a b suffix))=left++map localVote new++right.
Proof.
  intros A B C D a b l r.
  assert (M:forall us, masks (map solo us)=map localVote us).
  { intro us. unfold masks. induction us as [|u us IH];[reflexivity|].
    cbn [map]. now rewrite solo_value,IH. }
  rewrite !protected_strip by assumption. fold a b. rewrite translated_run.
  assert (J:forall x y, masks (x++y)=masks x++masks y) by (intros;apply distribute).
  now rewrite !J,!M,move_masks.
Qed.
Print Assumptions replace_strip.

(* Pointwise superposition at fixed dependencies. A detector can change
   structural and inline damage independently. The through coordinates
   are those already collected from ALL detectors. Changes to the span
   graph itself are covered by arbitrary_splice rather than this lemma. *)
Record Evidence := evidence {
  basis:Unit; extraStructural:bool; extraInline:bool
}.
Inductive Layer := Remaining | Additional | Combined.
Definition observe layer e :=
  let u:=basis e in
  let f:=extraStructural e in
  let g:=extraInline e in
  let withDamage x y:=unitOf (raw u) (code u) (grid u) x y (last u) in
  match layer with
  | Remaining=>u
  | Additional=>withDamage f g
  | Combined=>withDamage (orb (structuralFault u) f) (orb (inlineFault u) g)
  end.
Inductive combined : list bool -> list bool -> list bool -> Prop :=
  | noEntries : combined [] [] []
  | nextEntry a b xs ys zs :
      combined xs ys zs -> combined (a::xs) (b::ys) (orb a b::zs).
Lemma combined_append l r u a b c :
  combined l r u -> combined a b c -> combined (l++a) (r++b) (u++c).
Proof. intro H. induction H;[auto|intro;constructor;auto]. Qed.
Lemma same_cut layer i bound e es :
  stopAt i bound (observe layer e) (map (observe layer) es)=
  stopAt i bound (basis e) (map basis es).
Proof. now destruct es,layer. Qed.
Lemma cumulative e f g :
  orb (orb f g) (damaged (observe Combined e))=
  orb (orb f (damaged (observe Remaining e))) (orb g (damaged (observe Additional e))).
Proof.
  destruct e as [[s c t a b j] x y].
  now destruct c,a,b,x,y,f,g.
Qed.
Lemma paint_vote e f g :
  output (orb f g) (observe Combined e)=
  orb (output f (observe Remaining e)) (output g (observe Additional e)).
Proof.
  destruct e as [[s c t a b j] x y].
  now destruct c,f,g,s.
Qed.
Definition groupMasks layer f xs :=
  masks (map (fun u=>(u,output f u)) (map (observe layer) xs)).
Lemma paint_combined f g xs :
  combined (groupMasks Remaining f xs) (groupMasks Additional g xs)
           (groupMasks Combined (orb f g) xs).
Proof.
  unfold groupMasks,masks. induction xs as [|e es IH];[constructor|].
  cbn [map snd]. rewrite paint_vote. now constructor.
Qed.
Definition runMasks layer i b f p xs :=
  masks (sweep i b f (map (observe layer) p) (map (observe layer) xs)).
Lemma masks_join x y : masks (x++y)=masks x++masks y.
Proof. apply distribute. Qed.
Theorem combining xs : forall i b f g p,
  combined (runMasks Remaining i b f p xs)
           (runMasks Additional i b g p xs)
           (runMasks Combined i b (orb f g) p xs).
Proof.
  induction xs as [|u us IH];intros i b f g p;[constructor|].
  unfold runMasks. cbn [map sweep]. rewrite !same_cut,cumulative.
  assert (Z:forall layer,
     map (observe layer) p++[observe layer u]=map (observe layer) (p++[u])).
  { intro layer. now rewrite distribute. }
  rewrite !Z.
  destruct (stopAt _ _ _ _).
  - rewrite !masks_join. apply combined_append;[apply paint_combined|].
    exact (IH (S i) 0 false false []).
  - exact (IH (S i) (reach b (last (basis u)))
        (orb f (damaged (observe Remaining u)))
        (orb g (damaged (observe Additional u))) (p++[u])).
Qed.
Definition evidenceMasks side xs := masks (parseUnits (map (observe side) xs)).
Theorem repair_overlay xs :
  combined (evidenceMasks Remaining xs) (evidenceMasks Additional xs)
           (evidenceMasks Combined xs).
Proof. exact (combining xs 0 0 false false []). Qed.
Fixpoint shown i mask :=
  match i,mask with _,[]=>false | 0,b::_=>b | S k,_::rest=>shown k rest end.
Lemma combined_point l r c :
  combined l r c -> forall i, shown i c=orb (shown i l) (shown i r).
Proof.
  intro H. induction H;intros [|k];try reflexivity. apply IHcombined.
Qed.
Theorem restored_iff xs i :
  let was:=shown i (evidenceMasks Combined xs) in
  let now:=shown i (evidenceMasks Remaining xs) in
  let cleared:=shown i (evidenceMasks Additional xs) in
  (was=true /\ now=false <-> cleared=true /\ now=false) /\
  (now=true -> was=true).
Proof.
  cbn zeta. rewrite (combined_point (repair_overlay xs) i).
  destruct (shown i (evidenceMasks Remaining xs)),(shown i (evidenceMasks Additional xs));
    cbn;intuition discriminate.
Qed.
Print Assumptions repair_overlay.
Print Assumptions restored_iff.
