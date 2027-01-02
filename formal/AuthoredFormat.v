(* The semantic observation is a tagged product of authored fields.
   Text values below denote normalized Qt observations, including opaque
   values such as brushes and image placement. No hash is used. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering StringEditor Native NativeEdit Rank Balance
 Selection Restriction Damage Bridge Reload IndexedRows ScopeBoundaries OwnerKernel
 OwnerPath OwnerReplay SemanticProgram SemanticChange StructuralIntent.
Definition chunk (x:option Text):Text:=match x with
 |None=>[0]|Some s=>S (length s)::s end.
Definition encode xs:=flat_map chunk xs.
Lemma injective xs:forall ys,encode xs=encode ys -> xs=ys.
Proof.
 induction xs as [|[x|] xs IH];intros [|[y|] ys] H;try discriminate;try reflexivity.
 - change (S (length x)::(x++encode xs)=S (length y)::(y++encode ys)) in H.
   injection H as K R. apply split_equal in R as [-> E];[now rewrite (IH _ E)|exact K].
 - change (0::encode xs=0::encode ys) in H. injection H as E. now rewrite (IH _ E).
Qed.

(* The ordering mirrors sameInlineContent. Missing and present-but-empty
   fields have distinct tags, even next to arbitrary object payloads. *)
Record Attributes:=attributes {
 math:bool; image:bool; link:bool; reading:Text; rubyStyle:Text;
 target:Text; title:Text; css:Text;
 tex:Text; display:bool; pointSize:Text;
 imageName:Text; alt:Text; imageTitle:Text; placement:Text;
 bold:bool; italic:bool; strike:bool; underline:bool; fixedPitch:bool;
 foreground:Text; background:Text; alignment:nat; overline:bool
}.
Definition flag b:=Some [bit b].
Definition active b (s:Text):=if b:bool then Some s else None.
Definition fields pure verbatim a :=
 let prose:=negb (orb verbatim (image a)) in
 let picture:=andb (negb (math a)) (image a) in
 let styledMath:=andb (math a) (negb pure) in
 let ink:=orb styledMath prose in
 flag (math a)::flag (image a)::flag (link a)::
  Some (reading a)::Some (rubyStyle a)::Some (target a)::Some (title a)::
  active (negb (orb pure verbatim)) (css a)::
  active (math a) (tex a)::active (math a) [bit (display a)]::active (orb (negb (image a)) styledMath) (pointSize a)::
  active picture (imageName a)::active picture (alt a)::active picture (imageTitle a)::active picture (placement a)::
  active prose [bit (bold a)]::active prose [bit (italic a)]::active prose [bit (strike a)]::
  active ink [bit (underline a)]::active prose [bit (fixedPitch a)]::
  active ink (foreground a)::active ink (background a)::active prose [alignment a]::active prose [bit (overline a)]::[].
Definition key pure verbatim a:=encode (fields pure verbatim a).
Theorem no_collision pure verbatim a b :
 key pure verbatim a=key pure verbatim b <->fields pure verbatim a=fields pure verbatim b.
Proof. split;[apply injective|unfold key;now intros ->]. Qed.
Definition header style fence language (isCode:bool) :=
 encode (Some style::active isCode fence::Some language::[]).
Theorem code_style a b x y l m:
 header a x l true=header b y m true ->a=b /\ x=y /\ l=m.
Proof. intro E. apply injective in E. now injection E as -> -> ->. Qed.
Fixpoint observedFrom pure verbatim cursor (fragments:list (nat*Attributes)) :=
 match fragments with []=>[] | (z,a)::t=>
   run cursor z (key pure verbatim a)::observedFrom pure verbatim z t end.
Definition observed pure verbatim :=observedFrom pure verbatim 0.
Fixpoint atUnit p (fs:list (nat*Attributes)) :=
 match fs with
 | []=>None
 | (past,a)::t=>if Nat.ltb p past then Some a else atUnit p t end.
Lemma located pure verbatim fs p :
 styleAt p (observed pure verbatim fs)=option_map (key pure verbatim) (atUnit p fs).
Proof.
 unfold observed. generalize 0. induction fs as [|[z a] t IH];intro start;[reflexivity|].
 cbn [observedFrom styleAt endAt face atUnit]. destruct (Nat.ltb p z);[reflexivity|exact (IH z)].
Qed.
Theorem attribute_at pure verbatim fs gs p :
 styleAt p (observed pure verbatim fs)=styleAt p (observed pure verbatim gs) ->
 option_map (fields pure verbatim) (atUnit p fs)=option_map (fields pure verbatim) (atUnit p gs).
Proof.
 rewrite !located. destruct (atUnit p fs) as [a|],(atUnit p gs) as [b|];try discriminate;try reflexivity.
 cbn [option_map]. intro E. f_equal. apply (proj1 (no_collision pure verbatim a b)). exact (f_equal (fun o=>match o with Some t=>t|None=>[] end) E).
Qed.
Theorem fragment_stream pure x y a b fs gs :
 nativeMatch (row x 0 a (observed pure (code a) fs))
             (row y 0 b (observed pure (code b) gs))=true ->
 x=y /\ a=b /\ forall p,
 option_map (fields pure (code a)) (atUnit p fs)=option_map (fields pure (code b)) (atUnit p gs).
Proof.
 unfold nativeMatch. intros H. destruct (no_text_shortcut _ _ _ _ _ _ H) as [X [S [_ F]]].
 cbn [data shape runs] in X,S,F. subst. split;[reflexivity|]. split;[reflexivity|].
 intros p. apply attribute_at,F.
Qed.
Print Assumptions no_collision.
Print Assumptions fragment_stream.

(* Access by row number is independent of both the fragment boundaries
   and the number of preceding empty rows. *)
Fixpoint atRow (i:nat) (xs:list ObservedRow) :=
 match xs with
 | []=>None
 | h::t=>match i with 0=>Some h|S k=>atRow k t end
 end.
Lemma matching_row xs:forall ys,matchesRows xs ys=true ->forall i,
 match atRow i xs,atRow i ys with
 | Some a,Some b=>nativeMatch a b=true
 | None,None=>True
 | _,_=>False end.
Proof.
 induction xs as [|x xs IH];intros [|y ys] H i;try discriminate.
 cbn [matchesRows] in H. destruct (nativeMatch _ _) eqn:E;[|discriminate].
 destruct i;[exact E|]. cbn [atRow].
 destruct xs,ys;try discriminate;[destruct i;exact I|exact (IH _ H i)].
Qed.
Definition sameAttributes pure xs ys :=
 forall i x y a b edge1 edge2 fs gs,
 atRow i xs=Some (row x edge1 a (observed pure (code a) fs)) ->
 atRow i ys=Some (row y edge2 b (observed pure (code b) gs)) ->
 x=y /\ a=b /\ forall p,
 option_map (fields pure (code a)) (atUnit p fs)=option_map (fields pure (code b)) (atUnit p gs).
Theorem all_attributes xs ys:
 matchesRows xs ys=true ->forall pure,sameAttributes pure xs ys.
Proof.
 intros H pure i x y a b edge1 edge2 fs gs F G.
 pose proof (matching_row xs ys H i) as K. rewrite F,G in K.
 exact (fragment_stream pure x y a b fs gs K).
Qed.
Print Assumptions all_attributes.

(* Unlike presentation CSS, a text size is checked in every mode and
   on every verbatim run. Absence is encoded independently of the
   inherited display value. *)
Theorem text_size pure verbatim a b :
 image a=false ->
 fields pure verbatim a=fields pure verbatim b ->
 image b=false /\ pointSize a=pointSize b.
Proof.
 intros A. unfold fields,flag,active. rewrite A.
 destruct (image b);cbn [bit negb orb];[discriminate|].
 intro H. split;[reflexivity|]. injection H. intros. assumption.
Qed.
Theorem text_size_key pure verbatim a b :
 image a=false ->pointSize a<>pointSize b ->
 key pure verbatim a<>key pure verbatim b.
Proof.
 intros I D E. apply no_collision in E. exact (D (proj2 (text_size _ _ _ _ I E))).
Qed.
Print Assumptions text_size_key.
