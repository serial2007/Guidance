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

Lemma open_active ctx s :
  kind (scan ctx s)=Open -> exists levels m pad,
  next (scan ctx s)=context levels (Some m) pad.
Proof.
  unfold scan. destruct (if complete _ then _ else _) as [m|].
  - unfold insideScope. now destruct (snd _).
  - unfold freshScope. destruct (descend _ _) as [path p]. destruct (token p);[|discriminate].
    intro. eexists. eexists. eexists. reflexivity.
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

Lemma bare_read wave w :
  readFence (delimiter wave w)=Some (mark wave w true).
Proof.
  pose proof (emitted_header wave w []) as E.
  change (readFence (delimiter wave w++[])=Some (mark wave w true)) in E.
  assert (R:forall xs:Text,xs++[]=xs) by (induction xs;cbn;congruence).
  now rewrite R in E.
Qed.

(* Publication. Earlier faults cannot mark any opaque row. Conversely,
   no overlapping span can remove E from a nonempty orphan. *)

Require Import RowIntervals RetainedRows.
Fixpoint wellSplit (xs:list Text) :=
  match xs with []=>True | x::rest=>plain x=true /\ wellSplit rest end.

Lemma clean_marker wave w : plain (delimiter wave w)=true.
Proof.
  unfold delimiter. generalize (3+w). induction n;[reflexivity|].
  destruct wave;exact IHn.
Qed.

Definition repairedRoles unicode s := decideRows unicode beginScope (physical s).

(* Observe the first physical marker only after the actual connected-
   component sweep. The bounds and neighbouring damage can be arbitrary. *)
Definition firstRepair grid_ structural unmatched through neighbours xs :=
  match xs with
  | []=>false
  | r::_=>match parseUnits (fenceUnit r grid_ structural unmatched through::neighbours) with
    | []=>false | (_,repair)::_=>repair end
  end.

(* Justification of the early contains("...") filter in damaged().
   Even if the marker is preceded by an arbitrary mixture of consumed
   list and quote levels, it must have three consecutive physical units. *)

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

(* Candidate binding on departure. Both tests use the active context
   obtained from the actual opener. The probe on a copy can never reject
   a valid closure because Payload preserves all three context fields. *)

(* When both endpoints and the intervening live fragment contain complete
   groups, the inverse carries the self-contained capture bit. Neither
   direction borrows a list or relies on a list existing on the old E row. *)

(* A damaged row in a different lane cannot mask the candidate. The
   two ordinal equations hold for every prefix, including repeated text
   and arbitrary interleavings of noncandidates and opposite markers. *)
