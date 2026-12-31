(* Prove the decimal writer total on the image format's actual range.
   Qt supplies arbitrary observations. Nothing assumes that it handed
   the writer a dimension already in range or a well-formed label. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rank StringEditor Balance Bridge Restriction
 ImageLabelProgram ImageLabel.

Lemma times_step m n : m*S n=m*n+m.
Proof.
 induction m;[reflexivity|].
 change (S n+m*S n=n+m*n+S m).
 rewrite IHm, StringEditor.assoc,<-plus_n_Sm. reflexivity.
Qed.
Lemma times_order m a b : a<=b -> m*a<=m*b.
Proof.
 intro E. induction m;[apply le_n|].
 cbn [Nat.mul]. now apply plus_both.
Qed.
Lemma div_invariant n : forall q u, u<=9 ->
 let '(v,r):=Nat.divmod n 9 q u in
 r<=9 /\ 10*v+(9-r)=10*q+(9-u)+n.
Proof.
 induction n as [|n IH];intros q u H.
 - cbn [Nat.divmod]. now rewrite <-plus_n_O.
 - destruct u as [|u].
   + cbn [Nat.divmod]. specialize (IH (S q) 9 (le_n _)).
     rewrite times_step,<-plus_n_O in IH.
     rewrite <-plus_n_Sm. rewrite <-plus_n_Sm in IH. exact IH.
   + cbn [Nat.divmod]. specialize (IH q u (le_S_n _ _ (le_S _ _ H))).
     assert (K:9-u=S (9-S u)).
     { do 9 (destruct u;[reflexivity|]). do 9 apply le_S_n in H. inversion H. }
     rewrite K,<-plus_n_Sm in IH. rewrite <-plus_n_Sm. exact IH.
Qed.
Lemma ten_parts n :
 Nat.modulo n 10<=9 /\ 10*Nat.div n 10+Nat.modulo n 10=n.
Proof.
 pose proof (div_invariant n 0 9 (le_n _)) as H.
 unfold Nat.modulo,Nat.div. destruct (Nat.divmod n 9 0 9) as [q r].
 destruct H as [R E]. split;[|exact E].
 change (9-r<=9). do 9 (destruct r;[repeat constructor|]).
 repeat constructor.
Qed.

Fixpoint limit k := match k with 0=>1|S i=>10*limit i end.
Lemma smaller n i : n<limit (S i) -> Nat.div n 10<limit i.
Proof.
 intro L. destruct (ten_parts n) as [_ E].
 destruct (Nat.ltb (Nat.div n 10) (limit i)) eqn:D.
 - now apply le_bool.
 - apply less_true,le_bool in D. exfalso.
   apply (@no_cycle n). eapply trans;[exact L|].
   eapply trans;[exact (times_order 10 _ _ D)|]. pose proof (plus_left (10*Nat.div n 10) (Nat.modulo n 10)) as K. now rewrite E in K.
Qed.

Lemma digit_char r : r<=9 -> digit (48+r)=true.
Proof.
 intro H. do 10 (destruct r as [|r];[reflexivity|]).
 do 9 apply le_S_n in H. inversion H.
Qed.
Lemma accumulate q r : 10*q+(48+r)-48=10*q+r.
Proof.
 rewrite (StringEditor.comm 48 r),StringEditor.assoc. apply cancel_end.
Qed.
Theorem print_correct fuel : forall n tail,
 0<n -> n<limit fuel ->
 exists ds, printDigits fuel n tail=Some (ds++tail) /\ digits ds /\
 1<=length ds /\ length ds<=fuel /\
 forall rest, decimal (ds++rest) 0=decimal rest n.
Proof.
 induction fuel as [|k IH];intros n tail P L.
 - exfalso. exact (@no_cycle n (trans L P)).
 - destruct (ten_parts n) as [R E].
   pose proof (digit_char _ R) as D.
   cbn [printDigits]. destruct (Nat.div n 10) as [|q] eqn:Q.
   + exists [48+Nat.modulo n 10]. split;[reflexivity|].
     split;[now split|]. split;[constructor|]. split;[apply le_n_S,le_0_n|].
     intro rest. cbn [app decimal]. rewrite D,accumulate,E. reflexivity.
   + pose proof (smaller _ _ L) as Bound. rewrite Q in Bound.
     destruct (IH _ ((48+Nat.modulo n 10)::tail) (le_n_S _ _ (le_0_n _)) Bound)
       as [ds [A [B [C [F G]]]]].
     exists (ds++[48+Nat.modulo n 10]).
     split;[now rewrite <-app_assoc|]. split.
     * clear -B D. induction ds as [|x ds IH];[now split|].
       destruct B as [U V]. split;auto.
     * rewrite length_app. cbn [length]. rewrite <-plus_n_Sm,<-plus_n_O.
       split;[apply le_n_S,le_0_n|]. split;[now apply le_n_S|].
       intro rest. rewrite <-app_assoc,G. cbn [app decimal].
       now rewrite D,accumulate,E.
Qed.

Definition pixel n := 0<n /\ n<=8192.
Lemma normal_pixel n : pixel (bounded n).
Proof.
 unfold pixel,bounded. destruct n as [|n].
 - split;apply le_bool;reflexivity.
 - change (0<(if Nat.ltb 8192 (S n) then 8192 else S n) /\
           (if Nat.ltb 8192 (S n) then 8192 else S n)<=8192).
   destruct (Nat.ltb 8192 (S n)) eqn:E.
   + split;apply le_bool;reflexivity.
   + split;[apply le_n_S,le_0_n|now apply less_true,le_bool in E].
Qed.
Lemma print_field n : pixel n ->
 exists ds,printDigits 4 n []=Some ds /\ field ds /\ number ds=n.
Proof.
 intros [L U]. assert (K:8192<limit 4) by (apply le_bool;reflexivity).
 destruct (print_correct 4 n [] L (trans (le_n_S _ _ U) K)) as [ds [P [D [A [B F]]]]].
 rewrite ScopeBoundaries.append_nil in P.
 specialize (F []). rewrite ScopeBoundaries.append_nil in F.
 assert (W:validWidth (length ds)=true).
 { unfold validWidth. apply le_S in B. apply le_bool in A,B. now rewrite A,B. }
 exists ds. split;[exact P|]. split;[now split|].
 unfold number. rewrite W,F. cbn [decimal].
 unfold bounded. apply le_bool,less_false in U. rewrite U.
 destruct n;[inversion L|reflexivity].
Qed.

Lemma width_domain keep axes w :
 widthFor keep axes w=0 \/ pixel (widthFor keep axes w).
Proof. unfold widthFor. destruct (andb _ _);[right;apply normal_pixel|now left]. Qed.
Lemma height_domain axes w h :
 heightFor axes w h=0 \/ pixel (heightFor axes w h).
Proof. unfold heightFor. destruct (orb _ _);[now left|right;apply normal_pixel]. Qed.

Theorem emitted_axes cell keep axes width height :
 let w:=widthFor keep axes width in
 let h:=heightFor axes w height in
 exists sizes,validSizes sizes /\ printAxes cell w h=Some (metadata cell sizes) /\
  geometry sizes=RecoveryPath.placement w h [] [].
Proof.
 intros w h. destruct (width_domain keep axes width) as [A|A];fold w in A.
 - unfold h. rewrite A. exists None. repeat split.
 - destruct (print_field w A) as [x [P [D N]]].
   assert (W:Nat.eqb w 0=false) by (destruct w;[destruct A as [L _];inversion L|reflexivity]).
   unfold printAxes. rewrite W,P.
   destruct (height_domain axes w height) as [B|B];fold h in B.
   + rewrite B. exists (Some (x,[])). split;[split;auto|]. split.
     * unfold metadata,sized. rewrite ScopeBoundaries.append_nil. reflexivity.
     * cbn [geometry]. now rewrite N.
   + destruct (print_field h B) as [y [Q [E M]]].
     assert (H:Nat.eqb h 0=false) by (destruct h;[destruct B as [L _];inversion L|reflexivity]).
     rewrite H,Q. exists (Some (x,y)). split;[split;auto|]. split.
     * destruct y;[destruct E as [T _];discriminate|reflexivity].
     * cbn [geometry]. now rewrite N,M.
Qed.

(* No caller supplies decimal text, a chosen marker, or a width bound. *)
Theorem encoded_label text cell pure axes width height :
 let w:=widthFor (negb pure) axes width in let h:=heightFor axes w height in
 exists wire sizes,
  printAlt text cell pure axes width height=Some wire /\
  SourceMarkup.imageParts wire=(text,sizes) /\
  geometry sizes=RecoveryPath.placement w h [] [].
Proof.
 destruct (emitted_axes cell (negb pure) axes width height) as [sizes [V [P G]]].
 exists (writeAlt text (metadata cell sizes)),sizes. unfold printAlt.
 rewrite P. split;[reflexivity|]. split;[exact (image_label_round_trip text cell sizes V)|exact G].
Qed.
Print Assumptions encoded_label.
