(* Visual rows use signed Qt measurements rounded outwards. Object-only
   lines supply the translated object envelope. No application result is
   used to stand in for the physical row installed at the opposite end. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank
 FenceLookup Balance Selection Restriction RowLayout ReceiptSelection.
Require TypographyProgram.

Definition within (p q:Box):=fst p<=fst q /\ snd p<=snd q.
Fixpoint collect (xs:list Box) :=
 match xs with []=>(0,0) | x::t=>include (collect t) x end.
Fixpoint readings (xs:list Box) :=
 match xs with []=>(0,0) | x::t=>mergeReading (readings t) x end.
Lemma merged xs:readings xs=collect xs.
Proof.
 induction xs as [|[a d] xs IH];[reflexivity|].
 cbn [readings collect]. rewrite IH. destruct (collect xs);reflexivity.
Qed.
Lemma contains xs v:member v xs -> within v (collect xs).
Proof.
 induction xs as [|[a d] xs IH];[intros []|].
 intros [->|P];cbn [collect];unfold within.
 - destruct (collect xs);split;apply max_r.
 - destruct (IH P) as [A D]. destruct (collect xs) as [x z].
   split;[exact (trans A (max_l x a))|exact (trans D (max_l z d))].
Qed.
Lemma covered xs v:within v (collect xs)->collect (v::xs)=collect xs.
Proof.
 intros [A D]. cbn [collect]. destruct v, (collect xs);cbn in *.
 rewrite (max_reverse A),(max_reverse D);reflexivity.
Qed.
Lemma at_least a d s:a+d<=height a d s /\ s<=height a d s.
Proof.
 unfold height,TypographyProgram.extent. cbn [Nat.add].
 destruct (Nat.ltb s (a+d)) eqn:H.
 - apply le_bool in H. split;[apply le_n|exact (trans (le_S _ _ (le_n _)) H)].
 - split;[apply le_bool,less_true,H|apply le_n].
Qed.
Lemma metric h a d:
 let m:=text h a d in h<=fst m+snd m /\ d<=snd m.
Proof.
 unfold text,TypographyProgram.lower. cbn [fst snd].
 destruct (Nat.ltb a h) eqn:H;cbn [andb].
 - assert (A:a<=h) by (apply le_bool in H;exact (trans (le_S _ _ (le_n _)) H)).
   destruct (Nat.ltb d (h-a)) eqn:D.
   + rewrite (split_order _ _ (proj1 (le_bool _ _) A)). split;[apply le_n|].
     apply le_bool in D. exact (trans (le_S _ _ (le_n _)) D).
   + split;[|apply le_n]. apply less_true,le_bool in D.
     exact (trans (let e:=split_order _ _ (proj1 (le_bool _ _) A) in
              eq_ind _ (fun n=>n<=a+(h-a)) (le_n _) _ e) (plus_both (le_n _) D)).
 - split;[|apply le_n]. apply less_true,le_bool in H. exact (trans H (plus_left _ _)).
Qed.

(* A group may have any number of pieces in one visual row. The
   original caption can be split during preedit or by a style run. *)
Definition Group:=(nat*list Box)%type.
Definition ceiling (g:Group) :=
 let '(base,parts):=g in
 let '(a,d):=readings parts in high base (groupHeight a d).
Definition offset (g:Group):=rise (ceiling g) (fst (readings (snd g))).
Definition raiseBox g:Box:=(ceiling g,0).
Definition protects (up:nat) (g:Group) :=
 forall piece,member piece (snd g) ->
 let '(a,d):=piece in
 offset g+a<=up /\
 (a+d<>0 -> S (fst g+d)<=offset g).
Lemma lifted g up:ceiling g<=up->protects up g.
Proof.
 destruct g as [base parts]. intros C [a d] I.
 pose proof (contains _ _ I) as [P Q].
 unfold offset,ceiling in *. cbn [fst snd] in *. rewrite !merged in *.
 destruct (collect parts) as [x z]. cbn [fst snd] in *.
 unfold high,groupHeight,TypographyProgram.upper,rise in *.
 destruct (x+z) as [|n] eqn:E.
 - assert (T:a+d<=0) by (rewrite <-E;apply plus_both;assumption).
   assert (D:a+d=0) by now inversion T.
   assert (X:x<=0) by (rewrite <-E;apply plus_left).
   destruct x;[|inversion X]. destruct a;[|inversion P].
   split;[|congruence]. cbn in *. rewrite <-plus_n_O. destruct base;exact C.
 - change (1+base+S n<=up) in C.
   change (1+base+S n-x+a<=up /\ (a+d<>0->S (base+d)<=1+base+S n-x)).
   rewrite <-E,cancel_middle. split.
   + refine (trans _ C). rewrite (comm (1+base+z) a),<-E,(comm x z),(assoc (1+base) z x).
     rewrite (comm (1+base+z) x). apply plus_both;[exact P|apply le_n].
   + intro. exact (plus_both (le_n (S base)) Q).
Qed.

Definition Font:=(nat*nat*nat)%type.
Definition measure (f:Font):=let '(h,a,d):=f in text h a d.
Record Inputs:=input {
  fonts:list Font; objects:list Box; groups:list Group; scaled:nat
}.
Definition runs r:=map measure (fonts r)++objects r++map raiseBox (groups r).
Definition box r:=collect (runs r).
Definition exposed (g:Group):=negb (Nat.eqb (groupHeight (fst (readings (snd g))) (snd (readings (snd g)))) 0).
Fixpoint visibleOffsets (xs:list Group) :=
 match xs with []=>[] | g::t=>if exposed g then offset g::visibleOffsets t else visibleOffsets t end.
Definition offsets r:=visibleOffsets (groups r).
Definition Frame:=(nat*nat*nat*list nat)%type.
Definition frame y r:Frame:=
 let '(a,d):=box r in (place y a (height a d (scaled r)),offsets r).
Definition next (f:Frame):=snd (fst f).
Definition insert f r:=input (f::fonts r) (objects r) (groups r) (scaled r).
Fixpoint layout y rs:list Frame:=
 match rs with []=>[] | r::more=>
 let f:=frame y r in f::layout (next f) more end.

Definition aligned y rs:=
 forall pre r tail,rs=pre++r::tail->
 exists top,
 layout y rs=layout y pre++frame top r::layout (next (frame top r)) tail /\
 let '(a,d):=box r in
 top+a+d<=next (frame top r) /\ top+scaled r<=next (frame top r) /\
 (forall g,member g (groups r)->protects a g) /\
 (forall v,member v (objects r)->within v (a,d)) /\
 (forall h x z,member (h,x,z) (fonts r)->h<=a+d /\ x<=a /\ z<=d) /\
 (forall f,within (measure f) (a,d)->
    layout y (pre++insert f r::tail)=layout y rs).

Lemma in_map {A B} (f:A->B) xs x:member x xs->member (f x) (map f xs).
Proof. induction xs;[intros []|]. intros [->|X];[now left|right;now apply IHxs]. Qed.
Lemma local y r:
 let '(a,d):=box r in
 y+a+d<=next (frame y r) /\ y+scaled r<=next (frame y r) /\
 (forall g,member g (groups r)->protects a g) /\
 (forall v,member v (objects r)->within v (a,d)) /\
 (forall h x z,member (h,x,z) (fonts r)->h<=a+d /\ x<=a /\ z<=d) /\
 (forall f,within (measure f) (a,d)->frame y (insert f r)=frame y r).
Proof.
 destruct (box r) as [a d] eqn:B.
 assert (T:forall v,member v (runs r)->within v (a,d)).
 { intros v H. rewrite <-B. now apply contains. }
 pose proof (at_least a d (scaled r)) as [Q Z].
 unfold frame at 1 2. rewrite B. cbn [next place fst snd].
 split;[rewrite <-assoc;apply plus_both;[apply le_n|exact Q]|].
 split;[apply plus_both;[apply le_n|exact Z]|]. split.
 - intros g H. apply lifted. refine (proj1 (T (raiseBox g) _)).
   apply member_append;right. apply member_append;right. exact (in_map _ _ _ H).
 - split.
   + intros v H. apply T,member_append;right. apply member_append;now left.
   + split.
     * intros h x z H. assert (I:member (measure (h,x,z)) (runs r))
         by (apply member_append;left;exact (in_map _ _ _ H)).
       destruct (T _ I) as [A D]. destruct (metric h x z) as [M N].
       exact (conj (trans M (plus_both A D)) (conj A (trans N D))).
     * intros f V. assert (R:box (insert f r)=box r).
       { apply (covered (runs r) (measure f)). change (within (measure f) (box r)). now rewrite B. }
       unfold frame. now rewrite R.
Qed.
Theorem stable rs:forall y,aligned y rs.
Proof.
 intros y pre. revert y rs. induction pre as [|k pre IH];intros y rs r tail ->.
 - exists y. split;[reflexivity|]. pose proof (local y r) as H.
   destruct (box r) as [a d]. destruct H as [A [D [G [V [M I]]]]].
   refine (conj A (conj D (conj G (conj V (conj M _))))).
   intros f F. cbn [app layout]. now rewrite I.
 - destruct (IH (next (frame y k)) (pre++r::tail) r tail eq_refl) as [t [A Q]].
   exists t. cbn [layout app]. split;[now rewrite A|].
   destruct (box r) as [a d]. destruct Q as [U [D [G [V [M I]]]]].
   refine (conj U (conj D (conj G (conj V (conj M _))))).
   intros f F. now rewrite I.
Qed.

(* A missing measurement cannot be confused with an empty document.
   A panel is ordered by paragraph, then visual line and reading group
   in its source order, independent of the process-local QHash keys. *)
Definition Panel:=list (list Frame).
Record Observation:=observe {
 measured:option (list (list Inputs)); installed:Panel
}.
Definition equal (a b:Panel):{a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Definition inspect o :=
 match measured o with
 | None=>None
 | Some xs=>if equal (map (layout 0) xs) (installed o) then Some (installed o) else None end.
Definition placed o panel:=
 installed o=panel /\
 exists xs,measured o=Some xs /\ map (layout 0) xs=panel /\
    forall rs,member rs xs->aligned 0 rs.
Theorem recorded o p: inspect o=Some p->placed o p.
Proof.
 unfold inspect. destruct (measured o) as [xs|] eqn:E;[|discriminate].
 destruct (equal _ _) as [L|];[|discriminate]. injection 1 as <-.
 split;[reflexivity|]. exists xs. split;[exact E|].
 split;[exact L|]. intros;apply stable.
Qed.
