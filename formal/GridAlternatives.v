(* Prove source coverage for every dispatch outcome, independently of
   whether another interpretation of a bar would also have been possible. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Bridge Selection Restriction Damage Reload ScopeBoundaries InlineProgram InlineScope
 MathProgram MathScope MathKernel SourceLex SourceMarkup CellShieldProgram
 FieldSequence FieldAssembly ColumnSequence GridScanProgram.
Require SeamReparse ParserBytes.
Lemma pipe c t:atPipe c t=true -> c=124.
Proof.
 unfold atPipe,leading. repeat match goal with
 | |- context[if ?b then _ else _]=>destruct b eqn:?;try discriminate
 end. intro. now apply eqb_true.
Qed.
Lemma shorter {A} k (xs:list A): length (skipn k xs)<=length xs.
Proof.
 revert xs. induction k;intros [|x t];cbn [skipn length];try apply le_n;apply le_S,IHk.
Qed.
Definition layout off start s spans:=exists xs trailing,
 s=physical xs trailing /\ spans=layoutFields off start xs /\
 (xs=[] -> s=[]) /\ (xs=[] -> trailing=true).
Lemma rich_scan fuel off endCode:forall (prefix s:Text) start,length s<=fuel ->
 layout off start (prefix++s)
    (richFields fuel endCode off start (length prefix+start) s).
Proof.
 induction fuel as [|n IH];intros prefix s start H.
 all:destruct s as [|c t];try solve [inversion H].
 1,2: destruct prefix as [|h prefix].
 1,3: exists [],true;cbn [richFields length Nat.add];rewrite self_ltb;auto.
 1,2: exists [h::prefix],false;
   assert (B:Nat.ltb start (length (h::prefix)+start)=true)
   by (apply le_bool;apply le_n_S;rewrite comm;apply plus_left);
   cbn [richFields layoutFields];rewrite B,append_nil;repeat split;try discriminate.
 change (S (length t)<=S n) in H. apply le_S_n in H.
 cbn [richFields]. destruct (atPipe c t) eqn:P.
 - apply pipe in P. subst c.
   destruct (IH [] t (S (length prefix+start)) H) as [xs [b [E [X [N T]]]]].
   exists (prefix::xs),b. rewrite with_bar.
   + cbn [layoutFields]. split;[now rewrite <-E|]. split;[now f_equal|]. split;discriminate.
   + destruct xs;[right;now apply T|left;discriminate].
 - set (k:=skipMore endCode (length prefix+start) c t).
   pose proof (IH (prefix++c::firstn k t) (skipn k t) start (trans (shorter k t) H)) as Z.
   rewrite <-app_assoc in Z. cbn [app] in Z. rewrite SeamReparse.partition in Z.
   rewrite length_app in Z. cbn [length] in Z.
   replace (length prefix + S (length (firstn k t)) + start)
     with (length (firstn k t)+S (length prefix+start)) in Z.
   + exact Z.
   + rewrite <-!plus_n_Sm. cbn [Nat.add]. rewrite !assoc. now rewrite (comm (length prefix)).
Qed.

(* The column cursor can combine consecutive fields without moving either
   of the exterior boundaries. Any swallowed bar remains in the payload. *)
Lemma join_two x y rest trailing :
 physical (x::y::rest) trailing=physical ((x++124::y)::rest) trailing.
Proof.
 destruct rest,trailing;cbn [physical];now rewrite <-?app_assoc.
Qed.
Lemma group_layout k :forall x xs off start,
 let '(h,r):=through k (span (off+start) (off+(length x+start)) false)
      (layoutFields off (S (length x+start)) xs) in
 exists v vs,
 h=span (off+start) (off+(length v+start)) false /\
 r=layoutFields off (S (length v+start)) vs /\
 length vs<=length xs /\
 forall b,physical (x::xs) b=physical (v::vs) b.
Proof.
 induction k as [|k IH];intros x xs off start.
 - exists x,xs. repeat split;apply le_n.
 - destruct xs as [|y ys];[exists x,[];repeat split;apply le_n|].
   cbn [layoutFields through first stop].
   assert (B:length (x++124::y)+start=length y+S (length x+start)).
   { rewrite length_app. cbn [length]. rewrite <-!plus_n_Sm. cbn [Nat.add]. rewrite !assoc.
     now rewrite (comm (length x)). }
   rewrite <-B.
   specialize (IH (x++124::y) ys off start).
   destruct (through _ _ _) as [h r].
   destruct IH as [v [vs [A [C [D E]]]]].
   exists v,vs. split;[exact A|]. split;[exact C|].
   split;[now apply le_S|]. intro b. now rewrite join_two,E.
Qed.
Lemma whole_layout fuel hits total n :forall i xs off start,length xs<=fuel ->
 exists vs,wholeFields fuel hits total n i (layoutFields off start xs)=layoutFields off start vs /\
 (forall b,physical xs b=physical vs b) /\ (vs=[] ->xs=[]).
Proof.
 induction fuel as [|fuel IH];intros i [|x xs] off start H;
 try solve [inversion H|exists [];repeat split;reflexivity].
 change (S (length xs)<=S fuel) in H. apply le_S_n in H.
 cbn [layoutFields wholeFields]. destruct (hits i) as [b rhs].
 set (z:=groupEnd b i rhs total n).
 pose proof (group_layout (z-i) x xs off start) as K.
 destruct (through _ _ _) as [h r].
 destruct K as [v [vs [A [B [L Q]]]]]. subst h r.
 destruct (IH (S z) vs off (S (length v+start)) (trans L H)) as [next [E [F G]]].
 exists (v::next). split;[now rewrite E|]. split;[|discriminate].
 intro closing. rewrite Q. destruct vs,next;try reflexivity;try solve [specialize (G eq_refl);discriminate].
 - cbn [layoutFields wholeFields] in E. destruct fuel;discriminate.
 - rewrite !with_bar by (left;discriminate). now rewrite F.
Qed.

Theorem every_alternative n off start s endCode hits trailing :
 layout off start s (columns n off start s endCode hits trailing).
Proof.
 pose proof (raw_scan (length s) off [] s start (le_n _)) as R.
 change (layout off start s (rawFields off start start s)) in R.
 pose proof (rich_scan (length s) off endCode [] s start (le_n _)) as M.
 change (layout off start s (richFields (length s) endCode off start start s)) in M.
 assert (W:forall rs,layout off start s rs ->
     layout off start s (wholeFields (length rs) hits (length rs) n 0 rs)).
 { intros rs [xs [close [E [X [A B]]]]]. subst rs.
   rewrite arity.
   destruct (whole_layout (length xs) hits (length xs) n 0 xs off start (le_n _))
      as [vs [D [F G]]].
   exists vs,close. rewrite D. split;[now rewrite <-F|]. auto. }
 specialize (W _ R).
 assert (Finish:forall spans,layout off start s spans ->
         layout off start s (closeRow off start spans)).
 { intros spans [[|x xs] [b [E [H [A B]]]]];subst spans.
   - exists [[]],false. repeat split;try discriminate;exact E.
   - exists (x::xs),b;auto. }
 unfold columns. apply Finish. unfold gridChoice,fieldChoice,extraChoice.
 repeat match goal with |-context[if ?b then _ else _]=>destruct b end;assumption.
Qed.
Theorem selected_columns read s lookup off start n code hits trailing :
 ParserBytes.bounded s ->
 exists cells closing ps fs tail,
   columns n off start s code hits trailing=layoutFields off start cells /\
   s=physical cells closing /\
   Grid lookup closing 0 cells ps /\ assemble [] ps=(fs,tail) /\
   row fs tail=s /\ Agenda read fs tail.
Proof.
 intro W.
 destruct (every_alternative n off start s code hits trailing) as [cells [closing [E [K _]]]].
 destruct (grids lookup closing cells 0) as [ps [G F]].
 assert (A:s=flatten ps) by now rewrite F.
 rewrite A in W. pose proof (supplied read ps W) as B.
 destruct (assemble [] ps) as [fs tail] eqn:J. rewrite <-A in B.
 exists cells,closing,ps,fs,tail. split;[exact K|]. split;[exact E|]. auto.
Qed.
Print Assumptions every_alternative.
Print Assumptions selected_columns.

Require SemanticChange.
Lemma cancel a b c:a+b=a+c -> b=c.
Proof. induction a;intro H;[exact H|]. now apply IHa,eq_add_S. Qed.
Lemma cancel_end a b c:a+c=b+c -> a=b.
Proof. rewrite (comm a c),(comm b c). apply cancel. Qed.
Definition endPart xs b:=match xs with
 | []=>if b:bool then [124] else [] | _=>124::physical xs b end.
Lemma column_value x xs b: physical (x::xs) b=x++endPart xs b.
Proof. destruct xs,b;try reflexivity. symmetry;apply append_nil. Qed.
Theorem layout_unique off xs:forall ys p b c,
 layoutFields off p xs=layoutFields off p ys -> physical xs b=physical ys c ->
 xs=ys /\ (xs=[] \/ b=c).
Proof.
 induction xs as [|x xs IH];intros [|y ys] p b c K E;try discriminate;[auto|].
 cbn [layoutFields] in K. injection K as L R. apply cancel,cancel_end in L.
 rewrite !column_value in E. apply SemanticChange.split_equal in E as [-> T];[|assumption].
 destruct xs,ys;try discriminate.
 - destruct b,c;try discriminate;auto.
 - cbn [endPart] in T. injection T as D.
   destruct (IH _ _ _ _ R D) as [H [X|Y]];[discriminate|rewrite H,Y;auto].
Qed.

Lemma paragraph_unique xs:forall a ys b i,
 offsets paragraphMarker a xs i=offsets paragraphMarker b ys i ->
 join paragraphMarker a xs=join paragraphMarker b ys ->
 a=b /\ xs=ys.
Proof.
 induction xs as [|x xs IH];intros a [|y ys] b i R E;try discriminate;[auto|].
 cbn [offsets] in R. injection R as L R. apply cancel_end in L.
 cbn [join] in E. apply SemanticChange.split_equal in E as [-> T];[|assumption].
 change (38::35::120::50::48::50::57::59::join paragraphMarker x xs=
         38::35::120::50::48::50::57::59::join paragraphMarker y ys) in T.
 injection T as T. destruct (IH _ _ _ _ R T) as [-> ->]. auto.
Qed.
Lemma cell_unique next s p q : Cell next s p ->Cell next s q ->p=q.
Proof.
 intros [a [xs [E [R ->]]]] [b [ys [F [S ->]]]].
 destruct (paragraph_unique xs a ys b 0 (eq_trans (eq_sym R) S)
   (eq_trans (eq_sym E) F)) as [-> ->]. reflexivity.
Qed.
Lemma grid_unique lookup c xs i ps :Grid lookup c i xs ps ->
 forall qs,Grid lookup c i xs qs ->ps=qs.
Proof.
 intro G. induction G as [i|i x xs p t C G IH];intros qs K;inversion K;subst;[reflexivity|].
 f_equal;[eapply cell_unique;eassumption|]. destruct xs;[reflexivity|].
 f_equal. now apply IH.
Qed.
Definition Produces lookup s spans off start fs tail :=
 exists cells closing ps,spans=layoutFields off start cells /\
   s=physical cells closing /\ Grid lookup closing 0 cells ps /\ assemble [] ps=(fs,tail).
Theorem unique_payload lookup s spans off start fs tail gs rest :
 Produces lookup s spans off start fs tail ->Produces lookup s spans off start gs rest ->
 fs=gs /\ tail=rest.
Proof.
 intros [xs [c [ps [L [A [G E]]]]]] [ys [b [qs [R [B [K F]]]]]].
 destruct (layout_unique off xs ys start c b (eq_trans (eq_sym L) R)
  (eq_trans (eq_sym A) B)) as [-> [N|U]].
 - subst ys. inversion G. inversion K. subst. rewrite E in F. now injection F.
 - subst c. rewrite (grid_unique _ _ _ _ _ G _ K) in E. rewrite E in F. now injection F.
Qed.
Print Assumptions unique_payload.

(* One result for the actual order of the three alternatives. Start and
   offset belong to the original row. s is the admitted payload following
   the optional initial pipe, not an independently tokenized field. *)
Theorem dispatch read s lookup off start n code hits trailing :
 ParserBytes.bounded s ->
 let spans:=columns n off start s code hits trailing in
 exists fs tail,Produces lookup s spans off start fs tail /\
   row fs tail=s /\ Agenda read fs tail /\
   (forall gs rest,Produces lookup s spans off start gs rest ->
      gs=fs /\ rest=tail /\ receipts read gs rest=receipts read fs tail) /\
   (forall before p r after value,
    receipts read fs tail=before++(p,r)::after ->
    let fresh:=splice s p (FormulaReceiptsProgram.width r) value in
    exists front d tex rest,
    p=length front /\ FormulaReceiptsProgram.payload r=decodePayload (trim tex) /\
    selected s p (FormulaReceiptsProgram.width r)=
      FormulaWriterProgram.candidate d (FormulaReceiptsProgram.displayed r) tex /\
    fresh=front++value++rest /\
    splice fresh p (length value)
      (FormulaWriterProgram.candidate d (FormulaReceiptsProgram.displayed r) tex)=s /\
    SeamReparse.Reparsed read fresh).
Proof.
 intros W spans. destruct (selected_columns read s lookup off start n code hits trailing W)
  as [cells [closing [ps [fs [tail [L [E [G [D [B Q]]]]]]]]]].
 assert (A:Produces lookup s spans off start fs tail) by (exists cells,closing,ps;auto).
 exists fs,tail. split;[exact A|]. split;[exact B|]. split;[exact Q|]. split.
 - intros gs rest N. destruct (unique_payload _ _ _ _ _ _ _ _ _ N A) as [-> ->]. auto.
 - intros before p r after value H fresh.
   destruct (preserved _ _ _ _ D) as [_ S].
   assert (Y:ParserBytes.bounded (row fs tail)) by now rewrite B.
   pose proof (replace_at read fs tail before p r after value (S I) Y H) as R.
   cbv zeta in R. rewrite B in R. fold fresh in R.
   destruct R as [front [d [tex [rest [K [P [T [V [C [Z _]]]]]]]]]].
   exists front,d,tex,rest. exact (conj K (conj P (conj T (conj V (conj C Z))))).
Qed.
Print Assumptions dispatch.
