(* Group the observed clipboard rows from a single starting rank.
   The continuation flag is sameCodeBlock(previous,current), including
   owner key, delimiter, language and cell. No last rank is supplied. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Selection Restriction Damage ScopeBoundaries OwnerSurface SemanticProgram
 PaintPassProgram LayoutPolicyProgram.
Require TableDocument TablePayload OwnerSequence RowIntervals ClipboardWhitespace PublicTransfer PublicProgram
 OwnerPublication VisualRows TabGrid CodeGroupProgram CodeOwners SourceLex.

Definition Column:=(nat*option (bool*Text*Text*Text*bool)*option bool)%type.
Definition Presented:=(Structure*list Column)%type.
Definition text (r:Presented):=map (fun c=>fst (fst c)) (snd r).
Definition chars (s:Text):list Column:=map (fun c=>(c,None,Some true)) s.
Definition cell lang prior s:Presented:=(structural true prior lang,chars s).
Definition boundary (rs:list Presented):=match rs with
 | []=>True | r::_=>priorCode (fst r)=false end.
Fixpoint continuation (rs:list Presented):list Presented :=
 match rs with []=>[] |r::t=>if priorCode (fst r) then r::continuation t else [] end.
Definition take rs:=match rs with
 | []=>[]|h::t=>if code (fst h) then h::continuation t else [] end.
Definition address t items:=map (packet t) (flat_map (expand t) items).
Definition following t items (extra:list Row):=map (packet t) (flat_map (expand t) items++extra).
Lemma new_owner t items extra:boundary (map (packet t) extra) ->boundary (following t items extra).
Proof.
 intro B. destruct items as [|[xs|s l|g|n title| |k prefix depth check prior payload|raw] tail];try exact B;try reflexivity.
 assert (G:forall rows n h w suffix,boundary (map (packet t)
         ((down t h w n rows++[exitRow])++suffix))).
 { induction rows as [|[|x xs] rest IH];intros n h w suffix;[reflexivity|apply IH|].
   destruct x as [|[ink|label css text_] xs'];reflexivity. }
 unfold following. cbn [flat_map expand]. rewrite <-app_assoc. apply G.
Qed.
Definition preceding t items:=match items with
 | []=>[]|_=>map (packet t) (opening items++flat_map (expand t) items) end.
Lemma at_join before item after:opening (before++item::after)=
 (match before with []=>opening [item] | _=>opening before end).
Proof. destruct before as [|b t_];[now destruct item|reflexivity]. Qed.
Lemma continued t lang xs items extra :boundary (map (packet t) extra) ->
 continuation (map (cell lang true) xs++following t items extra)=map (cell lang true) xs.
Proof.
 intro X. induction xs.
 - pose proof (new_owner t items extra X) as B. cbn [map app].
   destruct (following t items extra);[reflexivity|]. cbn [continuation]. now rewrite B.
 - change (cell lang true a::continuation (map (cell lang true) xs++following t items extra)=
           cell lang true a::map (cell lang true) xs). now rewrite IHxs.
Qed.
Lemma read_text lang prior x:text (cell lang prior x)=x.
Proof. induction x;[reflexivity|]. change (a::text (cell lang prior x)=a::x). now rewrite IHx. Qed.
Lemma skip {A:Type} (pre rest:list A):skipn (length pre) (pre++rest)=rest.
Proof. induction pre;[reflexivity|assumption]. Qed.
Definition at_rank t before actual:=take (skipn (length (preceding t before)) actual).
Theorem exactly_one t before s lang after actual :
 actual=map (packet t) (OwnerSurface.layout t (before++OwnerSequence.Listing s lang::after)) ->
 at_rank t before actual=
 cell lang false (headRow (split s))::map (cell lang true) (tailRows (split s)).
Proof.
 intro E. unfold at_rank. rewrite E.
 set (extra:=closing (before++OwnerSequence.Listing s lang::after)).
 assert (D:OwnerSurface.layout t (before++OwnerSequence.Listing s lang::after)=
     (match before with []=>[]|_=>opening before++flat_map (expand t) before end)++
     flat_map (expand t) (OwnerSequence.Listing s lang::after)++extra).
 { destruct before as [|x before];[reflexivity|]. unfold OwnerSurface.layout.
   rewrite flat_join,<-!app_assoc. reflexivity. }
 assert (K:map (packet t) (match before with []=>[]|_=>opening before++flat_map (expand t) before end)=preceding t before)
    by now destruct before.
 rewrite D,RowIntervals.map_join,K,skip.
 cbn [flat_map]. rewrite <-app_assoc,RowIntervals.map_join,listing_rows.
 change (cell lang false (headRow (split s))::
    continuation (map (cell lang true) (tailRows (split s))++following t after extra)=cell lang false (headRow (split s))::map (cell lang true) (tailRows (split s))).
 rewrite continued;[reflexivity|apply closing_boundary].
Qed.
Definition exported (actual:list Presented):=match actual with
 | []=>None
 | h::_=>Some (language (fst h),map text actual) end.
Theorem copy_source t before s lang after actual :
 actual=map (packet t) (OwnerSurface.layout t (before++OwnerSequence.Listing s lang::after)) ->
 exported (at_rank t before actual)=Some (lang,physical s).
Proof.
 intro E. rewrite (exactly_one _ _ _ _ _ _ E).
 cbn [exported map]. rewrite read_text. unfold physical. f_equal. f_equal. f_equal.
 induction (tailRows (split s));[reflexivity|]. cbn [map]. now rewrite read_text,IHl.
Qed.

(* sameParagraphRole compares the previous neighbour, while
   takeCodeLines compares the first key throughout. Keep actual Qt keys
   arbitrary and prove both traversals stop at the same rank. *)
Module G:=CodeGroupProgram.
Lemma key_refl b a k:G.identity a=Some k ->G.identity b=Some k ->G.matches a b=true.
Proof.
 intros A B. unfold G.matches. rewrite A,B,!self_equal.
 assert (S:forall s,SourceLex.same s s=true).
 { induction s;[reflexivity|]. cbn [SourceLex.same]. now rewrite self_equal. }
 rewrite S. destruct (G.table k) as [[t c]|];cbn [G.sameCell];now rewrite ?self_equal.
Qed.
Lemma symmetry a b:G.matches a b=G.matches b a.
Proof.
 destruct (G.matches a b) eqn:H.
 - destruct (CodeOwners.matching _ _ H) as [k [A B]]. symmetry. now apply (key_refl _ _ k).
 - destruct (G.matches b a) eqn:I;[|reflexivity].
   destruct (CodeOwners.matching _ _ I) as [k [A B]]. now rewrite (key_refl _ _ k B A) in H.
Qed.
Fixpoint aligned prev rows actual:Prop:=
 match rows,actual with
 | [],[]=>True
 | r::rs,b::bs=>text r=G.payload b /\ priorCode (fst r)=G.matches b prev /\ aligned b rs bs
 | _,_=>False end.
Lemma two_walks rows:forall first prev actual,
 G.identity first=G.identity prev ->aligned prev rows actual ->
 map G.payload (fst (G.advance first actual))=map text (continuation rows).
Proof.
 induction rows as [|r rs IH];intros first prev [|b bs] I A;try contradiction;try reflexivity.
 destruct A as [V [J N]]. rewrite symmetry in J.
 assert (K:G.matches prev b=G.matches first b) by (unfold G.matches;now rewrite I).
 rewrite K in J. cbn [G.advance continuation]. rewrite J.
 destruct (G.matches first b) eqn:E;[|reflexivity].
 destruct (CodeOwners.matching _ _ E) as [k [P B]].
 specialize (IH first b bs ltac:(now rewrite P,B) N).
 destruct (G.advance first bs) as [ys tail]. cbn [map fst] in *. now rewrite V,IH.
Qed.
Definition issued rs s lang :=
 forall b bs row rest,rs=row::rest ->code (fst row)=true ->
 text row=G.payload b ->aligned b rest bs ->
 language (fst row)=lang /\ G.payload b::map G.payload (fst (G.advance b bs))=physical s.
Theorem same_group rs s lang :
 exported (take rs)=Some (lang,physical s) ->issued rs s lang.
Proof.
 intros E b bs row rest R K T A. rewrite R in E.
 cbn [take] in E. rewrite K in E. cbn [exported map] in E.
 rewrite <-T,(two_walks _ b b _ eq_refl A). injection E as Z P H. now rewrite Z,P,H.
Qed.

(* Apply geometry and grid decisions to the selected actual columns.
   The device supplies the measured bounds and the quotient for the next
   stop. An arbitrary Qt mirror must not change any projected row. *)
Definition box (r:Presented) leaf mirror width height step :=
 rowGeometry true leaf mirror (Nat.eqb (length (snd r)) 0) width height step.
Definition grid (c:Column) measure origin x k:=
 let step:=fst (pitch measure) in
 let four:=indentation columns in
 snd c=Some true ->fst (fst c)=9 ->
 origin+k*step<=x ->x<origin+S k*step ->
 length four=4 /\
 stop origin step k=origin+S k*(snd (pitch measure)*measure four) /\
 (forall n,x<origin+n*step ->S k<=n).
Definition visible (r:Presented) :=
 (forall leaf mirror other width height step,0<height ->
   box r leaf mirror width height step=box r leaf other width height step /\
   0<extent (box r leaf mirror width height step)) /\
 (forall pre c rest,snd r=pre++c::rest ->forall measure origin x k,grid c measure origin x k).
Lemma one_row r:visible r.
Proof.
 split.
 - intros. split;[apply VisualRows.one_projection|now apply VisualRows.existing_band].
 - intros pre c rest E measure origin x k. unfold grid. intros F Q A B.
   destruct (TabGrid.four_spaces measure) as [W V].
   destruct (TabGrid.next_column _ _ _ _ A B) as [_ [P N]].
   split;[exact W|]. split;[now rewrite <-V|exact N].
Qed.
Definition placement start (rs:list Presented):=
 forall left r right,rs=left++r::right ->
 let rank:=length left in
 code (fst r)=true /\ priorCode (fst r)=negb (Nat.eqb rank 0) /\
 (forall leaf mirror width height step,0<height ->0<width ->0<step ->
  let actual:=box r leaf mirror width height step in
  gutter (literal (fst r)) true (code (fst r)) true false false (start+rank) start actual=Some (S rank) /\
  0<extent actual /\ 0<backgroundWidth actual /\
  forall brush joinValid join,
    firstn 1 (bands (code (fst r)) true (positive step) (priorCode (fst r)) brush joinValid
              (extent actual) join)=[extent actual]).
Lemma after_first lang xs:forall left r right,
 map (cell lang true) xs=left++r::right ->exists x,r=cell lang true x.
Proof.
 induction xs;intros [|l t] r right H;try discriminate.
 - injection H as E _. exists a. now symmetry.
 - injection H as _ H. now apply (IHxs t r right).
Qed.
Lemma order_of_rows lang x xs start:
 placement start (cell lang false x::map (cell lang true) xs).
Proof.
 intros left r right E rank.
 assert (H:exists y,r=cell lang (negb (Nat.eqb rank 0)) y).
 { unfold rank. destruct left as [|l t].
   - injection E as A _. exists x. now symmetry.
   - injection E as _ A. exact (after_first lang xs t r right A). }
 destruct H as [y ->]. split;[reflexivity|]. split;[reflexivity|].
 intros leaf mirror width height step H W S actual.
 split;[exact (proj1 (VisualRows.visible_owner true leaf mirror (Nat.eqb (length (chars y)) 0) width height step start rank
    false false false 0 H W S))|].
 split;[now apply VisualRows.existing_band|]. split;[now apply VisualRows.no_missing_ink|].
 intros brush valid join.
 exact (proj2 (proj2 (proj2 (VisualRows.visible_owner true leaf mirror (Nat.eqb (length (chars y)) 0) width height step start rank
   (negb (Nat.eqb rank 0)) brush valid join H W S)))).
Qed.

Definition delivery t items actual:=
 (forall pre r post,actual=pre++r::post ->visible r) /\
 forall before s lang after,items=before++OwnerSequence.Listing s lang::after ->
 let observed:=at_rank t before actual in
 issued (skipn (length (preceding t before)) actual) s lang /\
 placement (length (preceding t before)) observed /\
 match exported observed with
 | None=>False
 | Some (label,lines)=>label=lang /\ lines=physical s /\
    forall name private rich,
    let block:=ClipboardWhitespace.codeSelection label lines name in
    let send:=PublicTransfer.packet block ClipboardWhitespace.richCopy private rich in
    send PublicProgram.Plain=Some (map PublicProgram.newline s) /\
    send PublicProgram.Html=Some s /\
    send PublicProgram.Markdown=Some (map PublicProgram.newline
       (PublicProgram.render (PublicProgram.Listing lang (physical s))))
 end.
Theorem same_selection t items actual :
 actual=map (packet t) (OwnerSurface.layout t items) ->
 delivery t items actual.
Proof.
 intro E. split;[intros;apply one_row|].
 intros before s lang after X observed. rewrite X in E.
 unfold observed. split;[apply same_group;exact (copy_source _ _ _ _ _ _ E)|]. split.
 - rewrite (exactly_one _ _ _ _ _ _ E). apply order_of_rows.
 - rewrite (copy_source _ _ _ _ _ _ E). split;[reflexivity|]. split;[reflexivity|].
   intros name private rich.
   pose proof (ClipboardWhitespace.exact_packet lang (physical s) name private rich) as A.
   rewrite OwnerPublication.payload in A. exact A.
Qed.
Print Assumptions same_selection.
