(* Discharge the range hypotheses of repair_intervals. The scanner can
   flag any units and connect arbitrary rows. Gaps may contain literal
   pipes, cell padding, invisible columns or whole untouched paragraphs. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor Native NativeEdit Rank Balance
 Bridge Selection Damage Restriction Reload ScopeProgram ScopeNative Scopes ScopeBoundaries
 TokenProgram RepairSeams.
Require TokenProjection SeamReparse.

(* A selected physical tag break is the LF at the end of a row, never
   the end of the last unterminated row. *)
Fixpoint tagPoints (tag:nat->bool) start (s:Text):list nat:=
 match s with []=>[]|c::t=>
 let later:=tagPoints tag (S start) t in
 if andb (tag start) (Nat.eqb c LF) then start::later else later end.
Lemma earlier s p ps q:q<=p -> Breaks s p ps -> Breaks s q ps.
Proof.
 intros L R. inversion R;subst;constructor;try assumption. eapply trans;eassumption.
Qed.
Lemma physical_points tag t:forall pre,
 Breaks (pre++t) (length pre) (tagPoints tag (length pre) t).
Proof.
 induction t as [|c t IH];intro pre;[constructor|].
 specialize (IH (pre++[c])). rewrite length_app,<-app_assoc in IH.
 replace (length pre+length [c]) with (S (length pre)) in IH
    by (cbn [length];now rewrite <-plus_n_Sm,<-plus_n_O).
 cbn [app] in IH. cbn [tagPoints]. destruct (andb _ _) eqn:E.
 - apply andb_iff in E as [_ C]. apply eqb_true in C. subst c. constructor;try assumption.
   + constructor.
   + rewrite length_app. cbn [length]. rewrite <-plus_n_Sm. apply le_n_S,plus_left.
   + unfold get. now rewrite drop_prefix.
 - exact (earlier _ _ _ _ (le_S _ _ (le_n _)) IH).
Qed.
(* Map each physical unit to its actual coordinates. Padding comes
   before the unit and never contributes to its owned source slice. *)
Record Layout:=placement { skip:Text; columns:nat; margin:nat }.
Definition blank:=placement [] 0 0.
Definition nextEntry l:=match l with []=>blank|e::_=>e end.
Fixpoint sourceOf (us:list ScopeNative.Unit) ls tail:Text:=
 match us with []=>tail|u::t=>skip (nextEntry ls)++raw u++sourceOf t (skipn 1 ls) tail end.
Fixpoint locate (paint:list (ScopeNative.Unit*bool)) ls offset :=
 match paint with []=>[]|(u,d)::t=>
 let e:=nextEntry ls in let x:=offset+length (skip e) in let y:=x+length (raw u) in
 let rest:=locate t (skipn 1 ls) y in
 if d then range x y (grid u) (columns e) (margin e)::rest else rest end.
Fixpoint picked (paint:list (ScopeNative.Unit*bool)):list Text:=
 match paint with []=>[]|(u,d)::t=>if d then raw u::picked t else picked t end.
Fixpoint nonempty (paint:list (ScopeNative.Unit*bool)):Prop:=
 match paint with []=>True|(u,d)::t=>(d=true -> raw u<>[]) /\ nonempty t end.
Lemma append_good a b:nonempty a -> nonempty b -> nonempty (a++b).
Proof. induction a as [|[u d] a IH];cbn;intuition. Qed.
Lemma issued_positive f xs:nonempty (map (fun a=>(a,output f a)) xs).
Proof.
 induction xs as [|u t IH];[exact I|]. split;[|exact IH].
 unfold output,report. intros E N. rewrite N in E. destruct f,(code u);discriminate.
Qed.
Lemma nonempty_sweep us:forall i bound fault pending,nonempty (sweep i bound fault pending us).
Proof.
 induction us as [|u t IH];intros i b f p;[exact I|].
 cbn [sweep]. destruct (stopAt _ _ _ _);[apply append_good;[apply issued_positive|]|];apply IH.
Qed.
Lemma relax n start low rs :Ordered n start rs -> low<=start -> Ordered n low rs.
Proof.
 intros O L. inversion O;subst;constructor;try assumption. eapply trans;eassumption.
Qed.
Theorem sourced paint:nonempty paint -> forall ls pre tail,
 let src:=pre++sourceOf (owners paint) ls tail in
 let rs:=locate paint ls (length pre) in
 Ordered (length src) (length pre) rs /\ map (rawRow src) rs=picked paint.
Proof.
 induction paint as [|[u d] t IH];intros N ls pre tail;[split;[constructor|reflexivity]|].
 destruct N as [P N]. cbn [owners map fst sourceOf locate picked]. cbv zeta.
 set (head:=pre++skip (nextEntry ls)).
 destruct (IH N (skipn 1 ls) (head++raw u) tail) as [O A].
 rewrite <-app_assoc in O,A. rewrite !length_app in O. rewrite length_app in A.
 change (map (@fst ScopeNative.Unit bool) t) with (owners t).
 rewrite (app_assoc pre (skip (nextEntry ls))). fold head.
 rewrite <-length_app. fold head.
 assert (H:length pre<=length head) by (unfold head;rewrite length_app;apply plus_left).
 destruct d.
 - split.
   + constructor;[exact H| | |].
     * cbn [first past]. destruct (raw u);[exfalso;apply P;reflexivity|].
       cbn [length]. rewrite <-plus_n_Sm. apply le_n_S,plus_left.
     * cbn [past]. rewrite !length_app,assoc. apply plus_left.
     * rewrite !length_app. exact O.
   + cbn [map]. f_equal;[|exact A].
     unfold rawRow. cbn [past first]. rewrite sub_plus. apply copy_exact.
 - split;[|exact A]. rewrite !length_app.
   eapply relax;[exact O|]. exact (trans H (plus_left _ _)).
Qed.
Theorem sweep_to_reparse read tag us ls tail base slots :
 let src:=sourceOf us ls tail in let hits:=parseUnits us in
 let rs:=locate hits ls 0 in let ps:=tagPoints tag 0 src in
 let foldedText:=foldTags rs ps src in
 let key:=TokenProjection.key base slots foldedText in
 Ordered (length src) 0 rs /\
 bodies (savedRows foldedText rs)=picked hits /\
 (forall p,covers rs p -> get foldedText p=get src p) /\
 SeamReparse.Reparsed read (mask key foldedText 0 rs).
Proof.
 intros src hits rs ps foldedText key.
 pose proof (sourced hits (nonempty_sweep _ _ _ _ _) ls [] tail) as O.
 cbn [app length] in O. unfold hits in O. rewrite all_units in O. fold hits src rs in O.
 destruct O as [L E]. split;[exact L|].
 pose proof (repair_intervals read src 0 ps rs base slots (physical_points tag src []) L) as A.
 cbn zeta in A. rewrite E in A. exact (proj2 A).
Qed.
Print Assumptions sweep_to_reparse.
