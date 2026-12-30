(* Origin of E in a container. The candidate is computed by the same
   nested prefix transducer as the renderer. No caller supplies an
   'allowed to close' bit. The suffix pruning observation is computed
   from raw strings independently of that transducer. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Operations Rendering Rank Balance NativeEdit FenceLookup
  FenceProgram FenceLexer Paste FenceWidth ScopeProgram ScopeNative Scopes
  ContainerProgram ContainerScope ContainerRepairProgram.
Set Implicit Arguments.

Lemma back_app (a b:Text) : backwards (a++b)=backwards b++backwards a.
Proof.
  induction a as [|x xs IH].
  - cbn [backwards app]. induction (backwards b);cbn;congruence.
  - cbn [backwards app]. now rewrite IH,app_assoc.
Qed.
Lemma back_repeat n c : backwards (copies n c)=copies n c.
Proof.
  assert (L:forall k, copies k c++[c]=c::copies k c)
    by (induction k;cbn;congruence).
  induction n;[reflexivity|]. cbn [copies backwards]. now rewrite IHn,L.
Qed.
Lemma trim_right unicode s after : padding s=true ->
  rightTrim unicode (backwards s++after)=rightTrim unicode after.
Proof.
  revert after. induction s as [|x xs IH];intros after H;[reflexivity|].
  cbn [padding] in H. cbn [backwards]. rewrite <-app_assoc.
  destruct (Nat.eqb x 32) eqn:A.
  - apply eqb_true in A. subst. rewrite IH by exact H. reflexivity.
  - destruct (Nat.eqb x 9) eqn:B;[|discriminate].
    apply eqb_true in B. subst. rewrite IH by exact H. reflexivity.
Qed.
Lemma run_lower n c more :
  n<=fst (markerTail c (copies n c++more)).
Proof.
  induction n;[apply le_0_n|]. cbn [copies app markerTail].
  rewrite self_equal. destruct (markerTail c _) as [width rest] in *. now apply le_n_S.
Qed.
Lemma pad_prefix n s : suffixOf s (spaces n s).
Proof.
  revert s. induction n;intros s;[apply sameSuffix|].
  destruct s as [|x xs];[apply sameSuffix|]. cbn [spaces].
  destruct (Nat.eqb _ _);[|apply sameSuffix].
  destruct (IHn xs) as [p E]. exists (x::p). cbn [app]. f_equal. exact E.
Qed.
Lemma count_split c s w rest : markerTail c s=(w,rest) -> s=copies w c++rest.
Proof.
  revert w rest. induction s as [|x xs IH];intros w rest H;cbn [markerTail] in H.
  - injection H as H1 H2. now subst.
  - destruct (Nat.eqb c x) eqn:E.
    + apply eqb_true in E. subst x. destruct (markerTail c xs) as [n r].
      injection H as H1 H2. subst w rest. cbn [copies app]. now rewrite (IH n r eq_refl).
    + injection H as H1 H2. now subst.
Qed.
Lemma return_split s : s=rowText s \/ s=rowText s++[13].
Proof.
  induction s as [|x xs IH];[now left|]. destruct xs as [|y xs].
  - cbn [rowText]. destruct (Nat.eqb x 13) eqn:E;[|now left].
    apply eqb_true in E. subst. now right.
  - change (x::y::xs=x::rowText (y::xs) \/ x::y::xs=x::rowText (y::xs)++[13]).
    destruct IH;[left|right];now f_equal.
Qed.
Lemma boundary_shape s m : boundary s=Some m ->
  exists pre rest, s=pre++delimiter (tilde m) (extra m)++rest /\
                   bare m=padding rest.
Proof.
  unfold boundary. destruct (pad_prefix 3 s) as [pre E].
  destruct (spaces 3 s) as [|x xs];[discriminate|].
  destruct (Nat.eqb x 96) eqn:T,(Nat.eqb x 126) eqn:W;try discriminate;
  try (apply eqb_true in T,W;congruence).
  all: destruct (markerTail x xs) as [[|[|n]] tail] eqn:K;try discriminate.
  all: destruct (andb _ _) eqn:B;try discriminate;intro H;injection H as H;subst m.
  all: apply count_split in K;subst xs;exists pre,tail.
  - apply eqb_true in T. now subst x.
  - apply eqb_true in W. now subst x.
Qed.
Lemma trailing_enough unicode wave w left pad :
  padding pad=true -> 3+w<=trailing unicode wave (left++delimiter wave w++pad).
Proof.
  intro H. unfold trailing,delimiter. rewrite !back_app,back_repeat,<-app_assoc,trim_right by exact H.
  assert (E:rightTrim unicode (copies (3+w) (symbol wave)++backwards left)=
            copies (3+w) (symbol wave)++backwards left) by (destruct wave;reflexivity).
  rewrite E. apply run_lower.
Qed.
Lemma trim_return unicode wave left :
  trailing unicode wave (left++[13])=trailing unicode wave left.
Proof. unfold trailing. rewrite back_app. reflexivity. Qed.
Lemma physical_width unicode m s p :
  suffixOf s (pendingText p) -> genuineCloser m p=true ->
  3+extra m<=trailing unicode (tilde m) s.
Proof.
  intros [prefix E] H. unfold genuineCloser,closesLine in H.
  destruct (deep _ _);[discriminate|].
  destruct (boundary _) as [token|] eqn:B;[|discriminate].
  destruct (boundary_shape _ B) as [pre [pad [K P]]].
  unfold EditRender.closes in H. destruct (bare token);[|discriminate].
  assert (W:tilde m=tilde token).
  { destruct (tilde m),(tilde token);try discriminate;reflexivity. }
  assert (L:extra m<=extra token).
  { apply le_bool. destruct (tilde m),(tilde token);try discriminate;exact H. }
  rewrite W,E.
  destruct (return_split (pendingText p)) as [R|R].
  - rewrite R,K,app_assoc. eapply trans;[apply plus_both;[apply le_n|exact L]|].
    now apply trailing_enough.
  - rewrite R,app_assoc,trim_return,K,app_assoc.
    eapply trans;[apply plus_both;[apply le_n|exact L]|]. now apply trailing_enough.
Qed.
Print Assumptions physical_width.

(* The independent grammar terminates before the first row not owned by
   every parent. Content of a list item or quote cannot consume a matching
   marker in a different container. *)
Definition continued levels s := stay levels (pos s 0 0).
Fixpoint paired levels m (lines:list Text) : bool :=
  match lines with []=>false | x::xs=>
    let d:=continued levels x in
    if complete d then
      if genuineCloser m (position d) then true else paired levels m xs
    else false
  end.
Lemma fresh_kind levels pad p :
  kind (freshScope levels pad p)=Open \/ kind (freshScope levels pad p)=Prose.
Proof.
  unfold freshScope. destruct (descend _ _) as [path z]. destruct (token z);auto.
Qed.
Lemma inactive_kind levels pad s :
  kind (scan (context levels None pad) s)=Open \/
  kind (scan (context levels None pad) s)=Prose.
Proof.
  unfold scan. cbn [active]. destruct (complete _);apply fresh_kind.
Qed.
Lemma speculative_exact levels m pad lines :
  pendingClose (context levels (Some m) pad) lines=paired levels m lines.
Proof.
  induction lines as [|s tail IH];[reflexivity|].
  cbn [pendingClose paired]. destruct (complete (continued levels s)) eqn:C.
  - rewrite (held_inside levels m pad s C). unfold continued.
    destruct (genuineCloser _ _);[reflexivity|exact IH].
  - rewrite (release_scope levels (Some m) pad s C).
    destruct (inactive_kind levels pad s) as [E|E];now rewrite E.
Qed.
Lemma pair_bound unicode levels m lines :
  paired levels m lines=true ->
  3+extra m<=boundAfter unicode (tilde m) lines.
Proof.
  induction lines as [|s tail IH];[discriminate|].
  cbn [paired boundAfter]. destruct (complete (continued levels s));[|discriminate].
  destruct (genuineCloser _ _) eqn:G;intro H.
  - eapply trans;[|apply max_l].
    apply (@physical_width unicode m s (position (continued levels s)));[|exact G].
    apply (stay_suffix levels (pos s 0 0)).
  - eapply trans;[exact (IH H)|apply max_r].
Qed.
Theorem no_false_negative unicode levels m pad lines :
  fastClose unicode (context levels (Some m) pad) lines = paired levels m lines.
Proof.
  unfold fastClose. cbn [active]. rewrite speculative_exact.
  destruct (paired levels m lines) eqn:P.
  - apply pair_bound with (unicode:=unicode) in P. apply le_bool in P. now rewrite P.
  - now destruct (Nat.leb _ _).
Qed.
Print Assumptions no_false_negative.

Lemma open_active ctx s :
  kind (scan ctx s)=Open -> exists levels m pad,
  next (scan ctx s)=context levels (Some m) pad.
Proof.
  unfold scan. destruct (if complete _ then _ else _) as [m|].
  - unfold insideScope. now destruct (snd _).
  - unfold freshScope. destruct (descend _ _) as [path p]. destruct (token p);[|discriminate].
    intro. eexists. eexists. eexists. reflexivity.
Qed.
Theorem classify_opener unicode ctx s xs :
  kind (scan ctx s)=Open ->
  exists levels m pad,
    next (scan ctx s)=context levels (Some m) pad /\
    decideRows unicode ctx (s::xs)=
     if paired levels m xs then
       row s Opening::decideRows unicode (context levels (Some m) pad) xs
     else row s ErrorRow::decideRows unicode beginScope xs.
Proof.
  intro H. destruct (open_active ctx s H) as [levels [m [pad E]]].
  exists levels,m,pad. split;[assumption|].
  cbn [decideRows]. now rewrite H,E,no_false_negative.
Qed.
Theorem parent_exit unicode ctx opener x xs levels m pad :
  kind (scan ctx opener)=Open -> next (scan ctx opener)=context levels (Some m) pad ->
  complete (continued levels x)=false ->
  decideRows unicode ctx (opener::x::xs)=
    row opener ErrorRow::decideRows unicode beginScope (x::xs).
Proof.
  intros O E B. cbn [decideRows]. rewrite O,E,no_false_negative.
  cbn [paired]. now rewrite B.
Qed.

(* The only restrictions on the payload are physical UTF-16 tests:
   matching the ancestor paths and having no earlier compatible closer. *)
Fixpoint held levels m (lines:list Text) :=
  match lines with
  | []=>true
  | s::xs=>let d:=continued levels s in
     if complete d then
        if genuineCloser m (position d) then false else held levels m xs
     else false
  end.
Lemma held_prefix levels m lines tail :
  held levels m lines=true -> paired levels m (lines++tail)=paired levels m tail.
Proof.
  induction lines as [|x xs IH];[reflexivity|].
  cbn [held app paired]. destruct (complete _);[|discriminate].
  destruct (genuineCloser _ _);[discriminate|exact IH].
Qed.
Lemma literal_prefix unicode levels m pad lines tail :
  held levels m lines=true ->
  decideRows unicode (context levels (Some m) pad) (lines++tail)=
  map (fun s=>row s Code) lines++decideRows unicode (context levels (Some m) pad) tail.
Proof.
  induction lines as [|x xs IH];[reflexivity|].
  cbn [held app map]. destruct (complete _) eqn:C;[|discriminate].
  destruct (genuineCloser _ _) eqn:G;[discriminate|].
  cbn [decideRows]. rewrite (held_inside levels m pad x C).
  unfold continued in G. rewrite G. cbn [kind next]. intro H. now rewrite IH.
Qed.
Theorem close_restores unicode ctx opener levels m pad lines last rest :
  kind (scan ctx opener)=Open -> next (scan ctx opener)=context levels (Some m) pad ->
  held levels m lines=true ->
  complete (continued levels last)=true ->
  genuineCloser m (position (continued levels last))=true ->
  decideRows unicode ctx (opener::lines)=
     row opener ErrorRow::decideRows unicode beginScope lines /\
  decideRows unicode ctx (opener::lines++last::rest)=
     row opener Opening::map (fun s=>row s Code) lines ++
       row last Closing::decideRows unicode (context levels None pad) rest.
Proof.
  intros O E H C G. cbn [decideRows]. rewrite O,E,!no_false_negative.
  pose proof (held_prefix levels m lines [] H) as U.
  assert (L:lines++[]=lines) by (clear;induction lines;cbn;congruence).
  rewrite L in U. rewrite U,held_prefix by exact H.
  cbn [paired]. rewrite C,G,literal_prefix by exact H.
  cbn [decideRows]. rewrite (held_inside levels m pad last C).
  unfold continued in G. rewrite G. now split.
Qed.
Print Assumptions classify_opener.
Print Assumptions close_restores.

(* A family built from syntax alone, with no premise about a return
   value of the scanner. Any number of quotes containing one list, any
   payload (including false closes, tables and errors), both alphabets,
   arbitrary extra indentation in the data and an arbitrary suffix. *)
Fixpoint quotedRows depth s : Text :=
  match depth with 0=>s | S n=>62::32::quotedRows n s end.
Fixpoint path depth : list nat :=
  match depth with 0=>[2] | S n=>0::path n end.
Definition header depth wave w := quotedRows depth (45::32::delimiter wave w).
Definition content depth s := quotedRows depth (32::32::s).
Lemma continuing depth s :
  continued (path depth) (content depth s)=descended (path depth) (pos s 2 0) true.
Proof.
  unfold continued,content. induction depth as [|d IH].
  - now destruct s.
  - cbn [quotedRows path stay].
    change (let r:=stay (path d) (pos (quotedRows d (32::32::s)) 0 0) in
         descended (0::kept r) (position r) (complete r)=
       descended (0::path d) (pos s 2 0) true).
    now rewrite IH.
Qed.
Lemma nested_start depth wave w :
  let s:=header depth wave w in
  descend (length s) (pos s 0 0)=(path depth,pos (delimiter wave w) 2 0).
Proof.
  unfold header. induction depth as [|d IH].
  - now destruct wave.
  - cbn [quotedRows path length].
    set (s:=quotedRows d _).
    change ((let '(added,p):=descend (S (length s)) (pos s 0 0) in (0::added,p))=
            (0::path d,pos (delimiter wave w) 2 0)).
    (* An extra step of fuel is immaterial at a completed prefix. *)
    assert (Stable:forall n q, length (pendingText q)<=n ->
                  descend (S n) q=descend n q).
    { induction n as [|n J];intros q H.
      - pose proof (descend_terminal q H) as E. cbn [descend snd] in E.
        cbn [descend]. now rewrite E.
      - change ((match child q with
              | None=>([],q)
              | Some (step,p)=>let '(added,z):=descend (S n) p in (step::added,z)
             end)=(match child q with
              | None=>([],q)
              | Some (step,p)=>let '(added,z):=descend n p in (step::added,z)
             end)).
        destruct (child q) as [[step p]|] eqn:E;[|reflexivity].
        destruct (child_drops q E) as [c [l P]]. rewrite P in H.
        cbn [length] in H. apply le_S_n in H. rewrite length_app in H.
        assert (L:length (pendingText p)<=length l+length (pendingText p)).
        { clear. induction l;[constructor|now apply le_S]. }
        now rewrite J by exact (trans L H). }
    rewrite Stable by apply le_n. unfold s. now rewrite IH.
Qed.
Lemma bare_read wave w :
  readFence (delimiter wave w)=Some (mark wave w true).
Proof.
  pose proof (emitted_header wave w []) as E.
  change (readFence (delimiter wave w++[])=Some (mark wave w true)) in E.
  assert (R:forall xs:Text,xs++[]=xs) by (induction xs;cbn;congruence).
  now rewrite R in E.
Qed.
Lemma opening_child depth wave w :
  scan beginScope (header depth wave w) =
    view Open (pos (delimiter wave w) 2 0)
       (context (path depth) (Some (mark wave w true)) 0).
Proof.
  unfold scan. cbn [beginScope stay active parents openingIndent position complete kept].
  unfold freshScope. cbn [pendingText]. rewrite (nested_start depth wave w).
  unfold ContainerProgram.token. cbn [pendingText]. rewrite bare_read. now destruct wave.
Qed.
Lemma compatible_data depth m payload :
  ahead boundary m (map rowText payload)=false ->
  held (path depth) m (map (content depth) payload)=true.
Proof.
  induction payload as [|x xs IH];[reflexivity|]. cbn [ahead held map].
  rewrite continuing. cbn [complete position].
  unfold genuineCloser. cbn [pendingText]. destruct (closesLine _ _ _) eqn:C;[discriminate|].
  cbn [spare]. destruct (deep x 0);exact IH.
Qed.
Theorem every_nested_repair unicode depth wave payload rest :
  let w:=widthFor wave 0 (map rowText payload) in
  let open:=header depth wave w in
  let middle:=map (content depth) payload in
  let closing:=content depth (delimiter wave w) in
  let old:=decideRows unicode beginScope (open::middle) in
  let new:=decideRows unicode beginScope (open::middle++closing::rest) in
  old=row open ErrorRow::decideRows unicode beginScope middle /\
  new=row open Opening::map (fun x=>row x Code) middle++
      row closing Closing::decideRows unicode (context (path depth) None 0) rest.
Proof.
  intros w op middle endRow old new. unfold old,new.
  apply (@close_restores unicode beginScope op (path depth) (mark wave w true)
           0 middle endRow rest).
  - unfold op. now rewrite opening_child.
  - unfold op. now rewrite opening_child.
  - apply compatible_data. apply arbitrary_code_paste.
  - unfold endRow. now rewrite continuing.
  - unfold endRow. rewrite continuing. cbn [position].
    unfold genuineCloser,closesLine. cbn [pendingText]. rewrite <-physical_read,bare_read.
    unfold EditRender.closes. cbn [bare tilde extra]. rewrite leb_refl. now destruct wave.
Qed.
Print Assumptions every_nested_repair.

(* Publication. Earlier faults cannot mark any opaque row. Conversely,
   no overlapping span can remove E from a nonempty orphan. *)
Lemma flagPrefix xs : forall i bound front,
  xs<>[] -> exists tail, sweep i bound true front xs =
     map (fun v=>(v,output true v)) front ++ tail.
Proof.
  induction xs as [|x xs IH];intros i limit front N;[contradiction|].
  cbn [sweep orb]. destruct (stopAt _ _ _ _) eqn:E.
  - assert (L:forall (l r:list Unit) (f:Unit->Unit*bool),map f (l++r)=map f l++map f r)
      by (clear;induction l;intros;cbn;auto;now rewrite IHl).
    rewrite L,<-app_assoc. eexists. reflexivity.
  - destruct xs as [|y ys];[discriminate|].
    destruct (IH (S i) (reach limit (last x)) (front++[x]) ltac:(discriminate)) as [tail H].
    rewrite H. exists ((x,output true x)::tail).
    clear. induction front;[reflexivity|]. cbn [map app]. now rewrite IHfront.
Qed.
Theorem orphan_is_E s cell structural unmatched through neighbours :
  s<>[] ->
  let u:=fenceUnit (row s ErrorRow) cell structural unmatched through in
  exists suffix,parseUnits (u::neighbours)=(u,true)::suffix.
Proof.
  intros N u. assert (D:damaged u=true) by reflexivity.
  assert (F:output true u=true) by (unfold u;now destruct s).
  unfold parseUnits. cbn [sweep]. rewrite D. cbn [orb].
  destruct (stopAt _ _ _ _) eqn:C.
  - cbn [map app]. rewrite F. eexists. reflexivity.
  - destruct neighbours as [|x xs];[discriminate|].
    destruct (@flagPrefix (x::xs) 1 (reach 0 (last u)) [u] ltac:(discriminate)) as [tail H].
    cbn [app]. rewrite H. cbn [map app]. rewrite F. eexists. reflexivity.
Qed.
Theorem opaque_is_clear s cell structural unmatched through neighbours target :
  (target=Opening \/ target=Code \/ target=Closing) ->
  let u:=fenceUnit (row s target) cell structural unmatched through in
  exists suffix,parseUnits (u::neighbours)=(u,false)::suffix.
Proof.
  intros H u. assert (C:code u=true) by (unfold u;destruct H as [-> | [-> | ->]];reflexivity).
  unfold parseUnits. rewrite only_one;[|unfold isolated;rewrite C;now destruct (grid u)].
  unfold solo,output,report. rewrite C. destruct (damaged u);eexists;reflexivity.
Qed.
Print Assumptions orphan_is_E.
Print Assumptions opaque_is_clear.

Require Import RowIntervals RetainedRows.
Fixpoint wellSplit (xs:list Text) :=
  match xs with []=>True | x::rest=>plain x=true /\ wellSplit rest end.
Lemma allSplit s : wellSplit (physical s).
Proof.
  induction s as [|x xs IH];[now split|]. rewrite physical_cons. unfold front.
  destruct (Nat.eqb x LF) eqn:E;[now split|].
  destruct (physical xs) as [|y ys];[exact I|]. destruct IH as [A B].
  split;[cbn [plain];now rewrite E|exact B].
Qed.
Lemma clean_quote d s : plain (quotedRows d s)=plain s.
Proof. induction d;[reflexivity|exact IHd]. Qed.
Lemma clean_marker wave w : plain (delimiter wave w)=true.
Proof.
  unfold delimiter. generalize (3+w). induction n;[reflexivity|].
  destruct wave;exact IHn.
Qed.
Lemma unflatten first more :
  plain first=true -> wellSplit more ->
  physical (flatten (rows first more))=first::more.
Proof.
  revert first. induction more as [|x xs IH];intros first H L.
  - unfold flatten. cbn [headRow tailRows flat_map].
    assert (N:first++[]=first) by (clear;induction first;cbn;congruence).
    rewrite N. now apply just_one.
  - destruct L as [A B]. unfold flatten. cbn [headRow tailRows flat_map app].
    rewrite line_break by exact H. f_equal. exact (IH x A B).
Qed.
Lemma clean_contents depth text :
  wellSplit (map (content depth) (physical text)).
Proof.
  pose proof (allSplit text) as H. induction (physical text) as [|x xs IH];[exact I|].
  destruct H as [A B]. cbn [map wellSplit]. unfold content at 1.
  rewrite clean_quote. now split;[exact A|apply IH].
Qed.
Definition repairedRoles unicode s := decideRows unicode beginScope (physical s).
Theorem insert_close_undo_redo unicode depth wave text cuts :
  let data:=physical text in
  let w:=widthFor wave 0 (map rowText data) in
  let op:=header depth wave w in
  let middle:=map (content depth) data in
  let finish:=content depth (delimiter wave w) in
  let old:=flatten (rows op middle) in
  let h:=history [] old [] in
  let changed:=edit h (Replace (length old) 0 (LF::finish)) in
  let before:=row op ErrorRow::decideRows unicode beginScope middle in
  let after:=row op Opening::map (fun x=>row x Code) middle++[row finish Closing] in
  repairedRoles unicode (now h)=before /\
  repairedRoles unicode (now changed)=after /\
  repairedRoles unicode (now (undo changed))=before /\
  repairedRoles unicode (now (redo (undo changed)))=after /\
  repairedRoles unicode (readFile (pieces cuts (now changed)))=after.
Proof.
  intros data w op middle finish old h changed before after.
  assert (P:plain op=true).
  { unfold op,header. rewrite clean_quote. exact (clean_marker wave w). }
  assert (T:plain finish=true).
  { unfold finish,content. rewrite clean_quote. exact (clean_marker wave w). }
  assert (R:physical old=op::middle) by (apply unflatten;[exact P|apply clean_contents]).
  assert (X:changed=push h (old++LF::finish)).
  { unfold changed,edit. change (now h) with old. rewrite <-plus_n_O,leb_refl.
    unfold splice. rewrite full_prefix,<-plus_n_O.
    assert (D:skipn (length old) old=[]) by (clear;induction old;cbn;auto).
    rewrite D. assert (B:finish++[]=finish) by (clear;induction finish;cbn;congruence).
    cbn [app]. now rewrite B. }
  pose proof (@every_nested_repair unicode depth wave data []) as Y.
  rewrite X,read_pieces,undo_push,redo_push.
  change (now h) with old. change (now (push h (old++LF::finish))) with (old++LF::finish).
  unfold repairedRoles. rewrite last_break by exact T. rewrite R.
  change (decideRows unicode beginScope (op::middle)=before /\
          decideRows unicode beginScope ((op::middle)++[finish])=after) in Y.
  tauto.
Qed.
Print Assumptions insert_close_undo_redo.

(* Observe the first physical marker only after the actual connected-
   component sweep. The bounds and neighbouring damage can be arbitrary. *)
Definition firstRepair grid_ structural unmatched through neighbours xs :=
  match xs with
  | []=>false
  | r::_=>match parseUnits (fenceUnit r grid_ structural unmatched through::neighbours) with
    | []=>false | (_,repair)::_=>repair end
  end.
Lemma opener_flag s grid_ a b z left right :
  s<>[] ->
  firstRepair grid_ a b z left (row s ErrorRow::right)=true /\
  firstRepair grid_ a b z left (row s Opening::right)=false.
Proof.
  intro H. destruct (@orphan_is_E s grid_ a b z left H) as [x E].
  destruct (@opaque_is_clear s grid_ a b z left Opening (or_introl eq_refl)) as [y N].
  unfold firstRepair. now rewrite E,N.
Qed.
Theorem projected_roles unicode depth wave text cuts a b z neighbours :
  let data:=physical text in
  let w:=widthFor wave 0 (map rowText data) in
  let op:=header depth wave w in
  let old:=flatten (rows op (map (content depth) data)) in
  let h:=history [] old [] in
  let changed:=edit h (Replace (length old) 0 (LF::content depth (delimiter wave w))) in
  let flag:=fun s=>firstRepair false a b z neighbours (repairedRoles unicode s) in
  flag (now h)=true /\
  flag (now changed)=false /\
  flag (now (undo changed))=true /\
  flag (now (redo (undo changed)))=false /\
  flag (readFile (pieces cuts (now changed)))=false.
Proof.
  intros data w op old h changed flag.
  pose proof (@insert_close_undo_redo unicode depth wave text cuts) as Q.
  cbv zeta in Q. fold data w op old h changed in Q.
  destruct Q as [I [O [U [R S]]]]. unfold flag. rewrite I,O,U,R,S.
  assert (N:op<>[]) by (unfold op,header;destruct depth;discriminate).
  repeat split;[apply (proj1 (opener_flag _ _ _ _ _ _ N))|
                apply (proj2 (opener_flag _ _ _ _ _ _ N))|
                apply (proj1 (opener_flag _ _ _ _ _ _ N))|
                apply (proj2 (opener_flag _ _ _ _ _ _ N))|
                apply (proj2 (opener_flag _ _ _ _ _ _ N))].
Qed.
Print Assumptions projected_roles.

(* Justification of the early contains("...") filter in damaged().
   Even if the marker is preceded by an arbitrary mixture of consumed
   list and quote levels, it must have three consecutive physical units. *)
Theorem opener_in_source ctx s :
  kind (scan ctx s)=Open ->
  exists left wave right, s=left++delimiter wave 0++right.
Proof.
  intro H. destruct (payload_suffix ctx s) as [pre D].
  set (v:=pendingText (body (scan ctx s))) in *.
  assert (B:exists m,boundary (rowText v)=Some m).
  { unfold v,scan in *. destruct (if complete _ then _ else _) as [m|].
    - unfold insideScope in H. now destruct (snd _).
    - unfold freshScope in *. destruct (descend _ _) as [steps z].
      unfold ContainerProgram.token in *. destruct (deep _ _);[discriminate|].
      destruct (readFence _) as [t|] eqn:R;[|discriminate].
      exists t. rewrite physical_read in R. exact R. }
  destruct B as [m B]. destruct (boundary_shape _ B) as [p [rest [K _]]].
  exists (pre++p),(tilde m). unfold delimiter in *.
  destruct (return_split v) as [R|R].
  - exists (copies (extra m) (symbol (tilde m))++rest).
    rewrite D,R,K,<-app_assoc. reflexivity.
  - exists (copies (extra m) (symbol (tilde m))++rest++[13]).
    rewrite D,R,K. repeat rewrite <-app_assoc. reflexivity.
Qed.

(* This decision is over arbitrary strings at every depth. In the
   ordinary branch the remaining overlays still decide local damage.
   In the opening branch their truth values cannot alter the verdict. *)
Definition verdict levels indent s xs (a b:bool) z neighbours :=
  let ctx:=context levels None indent in
  let child:=next (scan ctx s) in
  match active child with
  | Some m=>negb (paired (parents child) m xs)
  | None=>firstRepair false a b z neighbours [row s Body]
  end.
Theorem any_opening unicode levels indent s xs a b z neighbours :
  firstRepair false a b z neighbours
      (decideRows unicode (context levels None indent) (s::xs)) =
  verdict levels indent s xs a b z neighbours.
Proof.
  unfold verdict. set (ctx:=context levels None indent).
  destruct (inactive_kind levels indent s) as [O|O];fold ctx in O.
  - destruct (classify_opener unicode ctx s xs O) as [children [m [pad [E R]]]].
    assert (N:s<>[]).
    { destruct (opener_in_source ctx s O) as [p [w [r A]]]. rewrite A.
      destruct p;discriminate. }
    rewrite E,R. cbn [parents active]. destruct (paired children m xs).
    + apply (proj2 (opener_flag _ _ _ _ _ _ N)).
    + apply (proj1 (opener_flag _ _ _ _ _ _ N)).
  - assert (I:active (next (scan ctx s))=None).
    { unfold ctx,scan in *. cbn [active] in *.
      destruct (complete _) in *;unfold freshScope in *;
        destruct (descend _ _) as [p z0] in *;destruct (token z0);try discriminate;reflexivity. }
    cbn [decideRows]. now rewrite O,I.
Qed.
Print Assumptions any_opening.

(* Candidate binding on departure. Both tests use the active context
   obtained from the actual opener. The probe on a copy can never reject
   a valid closure because Payload preserves all three context fields. *)
Lemma preflight levels m pad ending :
  canEnd (context levels (Some m) pad) ending =
  andb (complete (continued levels ending))
       (genuineCloser m (position (continued levels ending))).
Proof.
  unfold canEnd. destruct (complete (continued levels ending)) eqn:C.
  - rewrite (held_inside levels m pad ending C). unfold continued.
    now destruct (genuineCloser _ _).
  - rewrite (release_scope levels (Some m) pad ending C).
    destruct (inactive_kind levels pad ending) as [H|H];now rewrite H.
Qed.
Lemma traversed levels m pad middle ending :
  let ctx:=context levels (Some m) pad in
  crossGap ctx middle ending=andb (held levels m middle) (canEnd ctx ending).
Proof.
  cbn zeta. induction middle as [|s rest IH];[reflexivity|].
  cbn [held crossGap]. destruct (complete (continued levels s)) eqn:C.
  - rewrite (held_inside levels m pad s C). unfold continued.
    destruct (genuineCloser _ _);[reflexivity|exact IH].
  - rewrite (release_scope levels (Some m) pad s C).
    destruct (inactive_kind levels pad s) as [H|H];now rewrite H.
Qed.
Theorem candidate_exact levels m pad middle ending :
  boundPair (context levels (Some m) pad) middle ending =
    andb (held levels m middle)
         (andb (complete (continued levels ending))
           (genuineCloser m (position (continued levels ending)))).
Proof.
  unfold boundPair. rewrite traversed,preflight.
  destruct (held _ _ _),(complete _),(genuineCloser _ _);reflexivity.
Qed.
Theorem accepted_peers_restore unicode ctx opener middle ending levels m pad rest :
  kind (scan ctx opener)=Open ->
  next (scan ctx opener)=context levels (Some m) pad ->
  boundPair (context levels (Some m) pad) middle ending=true ->
  decideRows unicode ctx (opener::middle++ending::rest)=
  row opener Opening::map (fun x=>row x Code) middle++
  row ending Closing::decideRows unicode (context levels None pad) rest.
Proof.
  intros O N. rewrite candidate_exact. destruct (held _ _ _) eqn:H;[|discriminate].
  destruct (complete _) eqn:C;[|discriminate]. intro G.
  exact (proj2 (@close_restores unicode ctx opener levels m pad middle ending rest O N H C G)).
Qed.
Theorem nested_peers depth wave payload :
  let w:=widthFor wave 0 (map rowText payload) in
  let ctx:=next (scan beginScope (header depth wave w)) in
  let ending:=content depth (delimiter wave w) in
  boundPair ctx (map (content depth) payload) ending=true /\
  boundPair ctx [[120]] ending=false.
Proof.
  intros w ctx ending. unfold ctx. rewrite opening_child. cbn [next].
  rewrite !candidate_exact. split.
  - rewrite compatible_data by apply arbitrary_code_paste.
    unfold ending. rewrite continuing. cbn [position complete].
    unfold genuineCloser,closesLine. cbn [pendingText]. rewrite <-physical_read,bare_read.
    unfold EditRender.closes. cbn [bare tilde extra]. rewrite leb_refl. now destruct wave.
  - now destruct depth.
Qed.

(* When both endpoints and the intervening live fragment contain complete
   groups, the inverse carries the self-contained capture bit. Neither
   direction borrows a list or relies on a list existing on the old E row. *)
Theorem closed_list_transition priorList projectedList a b x y :
  let own:=folded true true true in
  listAllowed (collectItems own priorList) own true a b=true /\
  listAllowed (collectItems own projectedList) own true x y=true /\
  listAllowed (collectItems false true) false true false y=false.
Proof. repeat split. Qed.
Print Assumptions candidate_exact.
Print Assumptions accepted_peers_restore.
Print Assumptions nested_peers.
Print Assumptions closed_list_transition.

(* A damaged row in a different lane cannot mask the candidate. The
   two ordinal equations hold for every prefix, including repeated text
   and arbitrary interleavings of noncandidates and opposite markers. *)
Lemma tally_join index l r :
  tally index (l++r)=tally index l+tally index r.
Proof.
  induction l as [|[i|] xs IH];[reflexivity| |exact IH].
  cbn [app tally]. rewrite IH. now destruct (Nat.eqb i index).
Qed.
Theorem lane_neighbours index pre middle current :
  tally index middle=0 ->
  ordinal index (pre++Some index::middle) true current=S (tally index pre) /\
  ordinal index pre false current=S (tally index (pre++current::middle)).
Proof.
  intro H. unfold ordinal. rewrite !tally_join. cbn [tally].
  rewrite H,self_equal,<-!plus_n_Sm,<-!plus_n_O.
  destruct current;repeat split.
Qed.
Theorem skip_ordinary wave width bare middle :
  let index:=lane (Some (mark wave width bare)) in
  tally index (Some 0::None::Some (lane (Some (mark (negb wave) width bare)))::middle)
  =tally index middle.
Proof. now destruct wave. Qed.
Theorem rank_header depth wave width :
  candidateLane (header depth wave width)=lane (Some (mark wave width true)).
Proof.
  unfold candidateLane.
  assert (R:readFence (header depth wave width)=None) by (rewrite physical_read;destruct depth;reflexivity).
  rewrite R,opening_child. reflexivity.
Qed.
Print Assumptions lane_neighbours.
Print Assumptions rank_header.
