(* A candidate from the keyboard scanner is not permission to exit.
   Read the opener and first closer from the original physical rows.
   Observe the current row, caret and pending spelling separately. *)
From Corelib Require Import Lists.ListDef.
Require Import Kernel EditRender Operations Rendering StringEditor NativeEdit
  Restriction Rank Balance Damage FenceProgram FenceLexer MarkupProgram
  DelimiterProgram Delimiter.
Set Implicit Arguments.

Definition hits m row :=
  match readFence row with None=>false | Some end_=>nativeCloses m end_ end.
Fixpoint priorClose m payload :=
  match payload with
  | []=>false
  | line::rest=>orb (hits m line) (priorClose m rest)
  end.
Definition association header payload closing :=
  match readFence header with
  | Some m=>if priorClose m payload then None else
            if hits m closing then Some m else None
  | None=>None
  end.
Definition rowsOf rows := map rowText rows.
Definition paired header payload closing m :=
  boundary (rowText header)=Some m /\
  ahead boundary m (rowsOf payload)=false /\
  closesLine boundary m (rowText closing)=true.

Lemma hits_exact m line :
  hits m line=closesLine boundary m (rowText line).
Proof.
  unfold hits,closesLine. rewrite physical_read.
  destruct (boundary _); [apply close_exact|reflexivity].
Qed.
Lemma prior_exact m payload :
  priorClose m payload=ahead boundary m (rowsOf payload).
Proof.
  induction payload;[reflexivity|].
  cbn [priorClose rowsOf map ahead]. unfold rowsOf in IHpayload.
  now rewrite hits_exact,IHpayload.
Qed.
Theorem association_exact h rows z m :
  association h rows z=Some m <-> paired h rows z m.
Proof.
  unfold association,paired. rewrite physical_read. split.
  - destruct (boundary _) as [x|];[|discriminate].
    rewrite prior_exact,hits_exact.
    destruct (ahead _ _ _) eqn:P;[discriminate|].
    destruct (closesLine _ _ _) eqn:F;[|discriminate].
    intros [= ->]. auto.
  - intros [H [A Z]]. rewrite H,prior_exact,A,hits_exact,Z. reflexivity.
Qed.

(* The caller supplies the stream, not a fact that it was continuous.
   Any replacement, detachment, movement or other key breaks it.
   A read, save or paint cannot make two separate runs consecutive. *)
Inductive EditEvent :=
| TypeTick | OtherKey | Moved | Replaced | Detached | ReadOnlyEvent.
Fixpoint count events :=
  match events with
  | []=>0
  | TypeTick::rest=>S (count rest)
  | ReadOnlyEvent::rest=>count rest
  | _=>0
  end.
Definition codeStage n :=
  match n with 0=>Idle | 1=>Single | S (S _)=>Double end.

Definition fitsHeader h rows close n :=
  match association h rows close with
  | None=>false
  | Some m=>hits m (copies (S n) 96)
  end.

(* right is the suffix of this visual paragraph after the caret. following
   is the list of remaining payload rows in the same code group. *)
Definition decision h rows close (right:Text) (following:list Text) events escaped :=
  let edge:=fenceAtCaret true false (Nat.eqb (length right) 0)
                                   (Nat.eqb (length following) 0) in
  let proposal:=decide (codeStage (count events)) Backtick true edge false escaped false in
  authorize proposal true (fitsHeader h rows close (count events)).

Definition exitRule h rows close (right:Text) (following:list Text) events escaped :=
  right=[] /\ following=[] /\ escaped=false /\
  exists m, paired h rows close m /\ tilde m=false /\
    3+extra m<=S (count events).

Lemma marker_read k :
  readFence (copies (3+k) 96)=Some (mark false k true).
Proof.
  pose proof (emitted_header false k []) as H.
  cbn [token flat_map] in H.
  assert (A:forall xs:Text,xs++[]=xs) by (induction xs;cbn;congruence).
  rewrite A in H. exact H.
Qed.
Lemma matching_count h rows close k :
  fitsHeader h rows close (S(S k))=true <->
  exists m, paired h rows close m /\ tilde m=false /\ 3+extra m<=S(S(S k)).
Proof.
  unfold fitsHeader,hits. replace (S(S(S k))) with (3+k) by reflexivity. rewrite marker_read.
  split.
  - destruct (association _ _ _) as [m|] eqn:E;[|discriminate].
    rewrite close_exact. unfold EditRender.closes. cbn [bare tilde extra andb].
    destruct (tilde m) eqn:T;[discriminate|].
    intro L. exists m. split;[now apply association_exact|].
    split;[exact T|]. now do 3 apply le_n_S;apply le_bool.
  - intros [m [M [T L]]]. apply association_exact in M. rewrite M,close_exact.
    unfold EditRender.closes. rewrite T. cbn [bare tilde extra andb].
    apply le_bool. now do 3 apply le_S_n.
Qed.

Theorem exit_exact h rows close right following events escaped :
  decision h rows close right following events escaped=Fence <->
  exitRule h rows close right following events escaped.
Proof.
  unfold decision,exitRule. destruct right,following,escaped;
    try solve [split;[destruct (count events) as [|[|k]];discriminate|intuition discriminate]].
  destruct (count events) as [|[|k]].
  - split;[discriminate|]. intros [_ [_ [_ [m [_ [_ L]]]]]]. do 1 apply le_S_n in L; try apply le_S_n in L; inversion L.
  - split;[discriminate|]. intros [_ [_ [_ [m [_ [_ L]]]]]]. do 1 apply le_S_n in L; try apply le_S_n in L; inversion L.
  - cbn [codeStage decide fenceAtCaret authorize length Nat.eqb negb andb orb].
    pose proof (matching_count h rows close k) as L. destruct (fitsHeader _ _ _ _) eqn:T; split.
    + intros. repeat split;try reflexivity;now apply L.
    + reflexivity.
    + discriminate.
    + intros [_ [_ [_ Q]]]. apply L in Q. discriminate.
Qed.
Print Assumptions association_exact.
Print Assumptions exit_exact.

(* Compute the owner from the whole physical string. No opener, current
   block type, 'last row' bit or allowed-exit bit is supplied by a caller.
   The raw index includes the two still-visible ticks before the third
   key. The virtual empty payload acquires a physical row on first input. *)
Definition Site := (Marker*Text)%type.
Fixpoint locate (raw:list Text) (n:nat) (current:option Marker) : option Site :=
  match raw with
  | []=>None
  | line::tail=>
    match current with
    | None=>match n with
      | 0=>None
      | S k=>locate tail k
          (match readFence line with
           | Some m=>if priorClose m tail then Some m else None
           | None=>None end)
      end
    | Some m=>
      if hits m line then match n with
        | 0=>None | S k=>locate tail k None end
      else match n,tail with
        | S k,_=>locate tail k current
        | 0,next::_=>if hits m next then Some (m,rowText line) else None
        | _,_=>None end
    end
  end.
Fixpoint referenceSite (lines:list Text) (rank:nat) state : option Site :=
  match lines with
  | []=>None
  | r::tail=>
    let '(role,after):=EditRender.step boundary (fun _=>false) state r tail in
    match rank with
    | S k=>referenceSite tail k after
    | 0=>match role,after,tail with
      | Code,Some m,z::rest=>
        match EditRender.step boundary (fun _=>false) after z rest with
        | (Closing,_)=>Some (m,r) | _=>None end
      | _,_,_=>None end
    end
  end.

Theorem location_exact raw : forall row state,
  locate raw row state=referenceSite (rowsOf raw) row state.
Proof.
  induction raw as [|r tail IH];intros [|n] [m|];try reflexivity;
    cbn [locate referenceSite rowsOf map EditRender.step].
  - rewrite hits_exact. destruct (closesLine _ _ _);[reflexivity|].
    destruct tail as [|z rest];[reflexivity|]. rewrite hits_exact.
    cbn [map EditRender.step]. now destruct (closesLine _ m (rowText z)).
  - destruct (boundary _) as [t|];[now destruct (ahead _ _ _)|reflexivity].
  - rewrite hits_exact. destruct (closesLine _ _ _); apply IH.
  - rewrite physical_read. destruct (boundary _) as [t|];[|apply IH].
    rewrite prior_exact. unfold rowsOf in *. destruct (ahead _ _ _);apply IH.
Qed.

Definition typedRun k := copies (S k) 96.
Definition release (m:Marker) k :=
  let cmd:=decide (codeStage k) Backtick true true false false false in
  authorize cmd true (hits m (typedRun k)).
Theorem release_exact m k : release m k=Fence <->
  tilde m=false /\ 3+extra m<=S k.
Proof.
  destruct k as [|[|k]].
  - split;[discriminate|]. intros [_ L]. apply le_S_n in L. inversion L.
  - split;[discriminate|]. intros [_ L]. do 2 apply le_S_n in L. inversion L.
  - unfold release,hits,typedRun. replace (S(S(S k))) with (3+k) by reflexivity.
    rewrite marker_read,close_exact. unfold EditRender.closes.
    cbn [decide codeStage authorize tilde bare andb orb negb extra].
    destruct (tilde m);[split;[discriminate|intros [Q _];discriminate]|].
    destruct (Nat.leb (extra m) k) eqn:E;split.
    + intros. split;[reflexivity|]. do 3 apply le_n_S;now apply le_bool.
    + reflexivity.
    + discriminate.
    + intros [_ L]. do 3 apply le_S_n in L. now apply le_bool in L;rewrite L in E.
Qed.

Definition command s row column events :=
  match row,column with
  | Offset i,Offset j=>
    match locate (physical s) i None with
    | Some (m,r)=>if andb (Nat.eqb j (length r))
                            (Nat.leb (count events) j)
                  then release m (count events) else Literal
    | None=>Literal end
  | _,_=>Literal
  end.
Definition allowed s row column events :=
  exists i m r, row=Offset i /\ column=Offset (length r) /\
    referenceSite (rowsOf (physical s)) i None=Some (m,r) /\
    count events<=length r /\ tilde m=false /\ 3+extra m<=S (count events).

Theorem command_iff s row column events :
  command s row column events=Fence <-> allowed s row column events.
Proof.
  unfold allowed,command. split.
  - destruct row as [|i],column as [|j];try discriminate.
    rewrite location_exact. destruct (referenceSite _ _ _) as [[m r]|] eqn:O;[|discriminate].
    destruct (andb _ _) eqn:G;[|discriminate]. intro E.
    apply release_exact in E. apply andb_iff in G as [A B].
    apply eqb_true in A. apply le_bool in B. subst.
    exists i,m,r. auto 8.
  - intros [i [m [r [-> [-> [O [L [T W]]]]]]]].
    rewrite location_exact,O,self_equal,(proj1 (le_bool _ _) L).
    now apply release_exact.
Qed.
Print Assumptions location_exact.
Print Assumptions release_exact.
Print Assumptions command_iff.
