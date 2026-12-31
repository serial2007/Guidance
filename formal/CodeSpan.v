(* Maximal consecutive runs, not substrings, pair a code span. The only
   condition on the next item is that its first unit not extend the run.
   Stream assembly establishes that condition even for adjacent spans. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rank StringEditor Restriction SourceLex
 SourceMarkup ImageTarget AttributeCodec CodeSpanProgram CodePayload.
Set Implicit Arguments.

Lemma mirror_tick c : Nat.eqb c 96=tick c.
Proof.
 unfold tick. destruct (Nat.eqb c 96) eqn:A,(Nat.eqb 96 c) eqn:B;try reflexivity;
 [apply eqb_true in A|apply eqb_true in B];subst;discriminate.
Qed.
Lemma pad_single s : adjacentTicks s=false -> adjacentTicks (s++[32])=false.
Proof.
 induction s as [|c t IH];[reflexivity|]. cbn [app adjacentTicks].
 intro A. apply no_or in A as [L R]. rewrite IH by assumption.
 destruct t as [|d t];[now destruct (Nat.eqb c 96)|]. cbn [app headIs] in L |- *. now rewrite L.
Qed.
Lemma padded_edges s : s<>[] ->
 insideCode s<>[] /\ begins (insideCode s)=false /\ ends (insideCode s)=false.
Proof.
 intro N. unfold insideCode. destruct (padding s) eqn:A.
 - split;[discriminate|]. split;[reflexivity|].
   unfold ends. change (reverseText (32::s++[32])) with (reverseText ((32::s)++[32])).
   now rewrite back_join.
 - unfold padding in A. apply no_or in A as [A _]. apply no_or in A. auto.
Qed.
Lemma padded_units s : adjacentTicks s=false ->
 adjacentTicks (insideCode s)=false /\ ticks (insideCode s)=ticks s.
Proof.
 intro B. unfold insideCode. destruct (padding s);[|auto]. split.
 - change (adjacentTicks (s++[32])=false). now apply pad_single.
 - unfold ticks. cbn [any]. rewrite any_cat. now destruct (any tick s).
Qed.

(* The open run has length one when the data has no ticks and two
   when the body admits isolated ticks. The scan never stops inside. *)
Definition widthFor s := if ticks s then 2 else 1.
Lemma run_through s :
 adjacentTicks s=false -> ends s=false ->
 forall wide pos rest, (ticks s=true -> wide=true) ->
 let n:=if wide:bool then 2 else 1 in
 codeEnd n 0 pos (s++rest)=codeEnd n 0 (pos+length s) rest.
Proof.
 induction s as [|c t IH];intros A Z w pos rest W;[now rewrite <-plus_n_O|].
 destruct (tick c) eqn:C.
 - assert (N:t<>[]).
   { intro E. subst. change (tick c=false) in Z. congruence. }
   assert (R:begins t=false /\ adjacentTicks t=false).
   { cbn [adjacentTicks] in A. rewrite mirror_tick,C in A. now apply no_or. }
   rewrite rev_tail in Z by exact N.
   assert (T:ticks (c::t)=true).
   { unfold ticks. cbn [any]. now rewrite C. }
   specialize (W T). subst w.
   destruct R as [F B]. specialize (IH B Z true (S pos) rest (fun _=>eq_refl)).
   cbn [app length codeEnd]. rewrite mirror_tick,C,<-plus_n_Sm.
   etransitivity;[|exact IH]. destruct t as [|d u];[contradiction|].
   cbn [app codeEnd]. change (tick d=false) in F. now rewrite mirror_tick,F.
 - cbn [adjacentTicks] in A. apply no_or in A as [_ B].
   assert (F:ends t=false).
   { destruct t;[reflexivity|]. now rewrite rev_tail in Z by discriminate. }
   assert (V:ticks t=true -> w=true).
   { intro E. apply W. unfold ticks in *. cbn [any]. now rewrite E;destruct (tick c). }
   specialize (IH B F w (S pos) rest V).
   cbn [app length codeEnd]. rewrite mirror_tick,C,<-plus_n_Sm. now destruct w.
Qed.
Lemma close_run s pos rest : begins rest=false ->
 codeEnd (widthFor s) 0 pos (fence s++rest)=Some pos.
Proof.
 unfold widthFor,fence,ticks,tick.
 destruct (any _ s);destruct rest as [|c t];intro N;try now cbn [app codeEnd];destruct pos.
 all:change (tick c=false) in N;cbn [app codeEnd];rewrite (mirror_tick c),N;
     cbn;now destruct pos.
Qed.
Lemma open_run s mid rest : mid<>[] -> begins mid=false ->
 equalRun 96 (fence s++mid++rest)=widthFor s.
Proof.
 destruct mid as [|c t];[contradiction|]. intros _ N. change (tick c=false) in N.
 unfold widthFor,fence,ticks,tick. destruct (any _ s);
 cbn [app equalRun];unfold tick in N;now rewrite N.
Qed.

Lemma fence_size s : length (fence s)=widthFor s.
Proof. unfold fence,widthFor,ticks,tick. now destruct (any _ s). Qed.
Lemma exact_code_width more text rest : begins rest=false ->
 let code:=writeCode more text in codeWidth (code++rest)=Some (length code).
Proof.
 intro R. destruct (body_exact more text) as [N [A _]].
 set (body:=payload more text) in *.
 destruct (padded_edges N) as [M [F Z]].
 destruct (padded_units _ A) as [B W].
 pose proof (@run_through (insideCode body) B Z (ticks body) 0 (fence body++rest)
              (fun H=>eq_trans (eq_sym W) H)) as X.
 change (codeEnd (widthFor body) 0 0 (insideCode body++fence body++rest)=
    codeEnd (widthFor body) 0 (length (insideCode body)) (fence body++rest)) in X.
 rewrite close_run in X by assumption.
 assert (P:Nat.eqb (widthFor body) 0=false) by (unfold widthFor;now destruct (ticks body)).
 unfold writeCode,codeWidth. fold body. rewrite <-!app_assoc.
 rewrite (@open_run body _ _ M F),P.
 rewrite <-fence_size,drop_prefix,fence_size,X,!length_app,!fence_size,StringEditor.assoc. reflexivity.
Qed.

Lemma peel s rest :
 firstn (length (fence s++insideCode s++fence s)-widthFor s-widthFor s)
   (skipn (widthFor s) ((fence s++insideCode s++fence s)++rest))=insideCode s.
Proof.
 rewrite !length_app,<-fence_size,<-!app_assoc,sub_plus,cancel_end,drop_prefix,keep_prefix.
 reflexivity.
Qed.
Theorem code_round_trip refs prior more text rest :
 begins rest=false ->
 let raw:=writeCode more text in
 nextToken refs prior (raw++rest)=take (length raw) (CodeRun text).
Proof.
 intro R. pose proof (@exact_code_width more text _ R) as E.
 set (s:=payload more text).
 set (raw:=writeCode more text).
 assert (K:equalRun 96 (raw++rest)=widthFor s).
 { unfold raw,writeCode. rewrite <-!app_assoc.
   destruct (body_exact more text) as [N _]. destruct (padded_edges N) as [M [F _]].
   exact (@open_run s _ _ M F). }
 assert (Q:nextToken refs prior (raw++rest)=
    match codeWidth (raw++rest) with
    | Some w=>let n:=equalRun 96 (raw++rest) in
       take w (CodeRun (codeContent (firstn (w-n-n) (skipn n (raw++rest)))))
    | None=>errorAt (equalRun 96 (raw++rest)) end).
 { unfold raw,writeCode. fold s. unfold fence. now destruct (any _ s). }
 cbn zeta. fold raw in E |- *. rewrite Q,E,K.
 unfold raw,writeCode. fold s. rewrite peel. unfold s. now rewrite (recover_body more text).
Qed.
Print Assumptions exact_code_width.
Print Assumptions code_round_trip.
