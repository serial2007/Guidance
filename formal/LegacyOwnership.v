(* The compatibility reader and the metadata writer use the exact same
   physical envelope. A suffix-looking substring does not grant itself
   a replacement, even if both token strings happen to be identical. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Selection Restriction Damage Bridge Reload ScopeBoundaries InlineProgram
 SourceLex MathProgram LegacyProgram.
Require ImageTarget FieldAssembly DropFormats GridAlternatives PageSplice ParserBytes MergedRanges.

Lemma split_space p s:exists a,s=a++dropWhile p s.
Proof.
 induction s as [|x t IH];[exists [];reflexivity|].
 cbn [dropWhile]. destruct (p x);[|exists [];reflexivity].
 destruct IH as [a E]. exists (x::a). exact (f_equal (cons x) E).
Qed.
Lemma split_cr s:exists a,s=a++cr s.
Proof.
 destruct s as [|x t];[exists [];reflexivity|]. cbn [cr].
 destruct (Nat.eqb _ _);[exists [x]|exists []];reflexivity.
Qed.
Lemma unreverse s t: (exists a,reverseText s=a++t) ->exists b,s=reverseText t++b.
Proof.
 intros [a E]. exists (reverseText a). rewrite <-ImageTarget.back_join,<-E. symmetry. apply ImageTarget.back_twice.
Qed.
Lemma trimmed math s:exists t,s=stripEnd math s++t.
Proof.
 unfold stripEnd. apply unreverse. generalize (reverseText s). intro r.
 set (u:=match r with c::t=>if andb math (Nat.eqb c 10) then cr t else r|_=>r end).
 destruct (split_space (ws math) u) as [b E].
 assert (T:exists a,r=a++u).
 { unfold u. destruct r as [|c t];[exists [];reflexivity|].
   destruct (andb _ _);[|exists [];reflexivity].
   destruct (split_cr t) as [a A]. exists (c::a). exact (f_equal (cons c) A). }
 destruct T as [a T]. exists (a++b). now rewrite <-app_assoc,<-E.
Qed.
Lemma retained_prefix math s :exists t,s=LegacyProgram.edge math s++t.
Proof.
 unfold LegacyProgram.edge. apply unreverse. destruct math;[|apply split_space].
 destruct (reverseText s) as [|x t];[exists [];reflexivity|].
 destruct (split_cr t) as [a E]. exists (x::a). exact (f_equal (cons x) E).
Qed.
Lemma found pat s:forall i,findText pat s=Some i ->
 exists l r,s=l++pat++r /\ length l=i.
Proof.
 induction s as [|x t IH];intros i H;[discriminate|].
 cbn [findText] in H. unfold starts in H. destruct (stripStart _ _) as [rest|] eqn:X.
 - injection H as <-. exists [],rest. split;[exact (FieldAssembly.strip_inv _ _ _ X)|reflexivity].
 - destruct (findText pat t) as [n|] eqn:F;[|discriminate].
   injection H as <-. destruct (IH _ eq_refl) as [a [b [E L]]].
   exists (x::a),b. split;[now rewrite E|cbn [length];now rewrite L].
Qed.

(* Everything in this record is a slice of the current raw string. In
   particular bodyEnd may be smaller than the opening of the comment. *)
Definition Layout s f :=
 s=left f++token f++tail f /\
 (exists gap,left f=body f++gap) /\
 (exists data,token f=header (maths f)++data++suffix /\
        records f=91::data++[93]).
Lemma capEnd core: Operations.same (skipn (length core-length suffix) core) suffix=true ->
 length suffix<=length core.
Proof.
 intro H. apply DropFormats.values in H. rewrite <-H at 1.
 apply GridAlternatives.shorter.
Qed.
Lemma records_inside math pre data :
 selected (pre++header math++data++suffix) (length pre+length (header math)-1)
  (S (length pre+length (header math)+length data)-(length pre+length (header math)-1))
  =91::data++[93].
Proof.
 assert (E:exists v,header math=v++[91]).
 { exists (firstn (length (header math)-1) (header math)). now destruct math. }
 destruct E as [v V]. rewrite V,length_app,assoc. cbn [length].
 rewrite <-plus_n_Sm,<-plus_n_O. cbn [Nat.add].
 replace (S (length pre+length v)-1) with (length pre+length v)
   by now destruct (length pre+length v).
 rewrite !plus_n_Sm,sub_plus.
 rewrite <- (app_assoc v [91]),(app_assoc pre v),<-length_app.
 unfold selected. rewrite drop_prefix. cbn [app firstn].
 change (91::firstn (S (length data)) (data++suffix)=91::data++[93]).
 replace (S (length data)) with (length data+length [93]) by (cbn [length];now rewrite <-plus_n_Sm,<-plus_n_O).
 rewrite <-length_app. change (91::firstn (length (data++[93])) (data++[93]++45::45::62::[])=91::data++[93]).
 rewrite app_assoc,keep_prefix. reflexivity.
Qed.
Lemma locate_layout math s f :locate math s=Some f ->
 maths f=math /\ Layout s f.
Proof.
 unfold locate. cbv zeta.
 set (c:=stripEnd math s). set (z:=length c-length suffix).
 set (l:=rowStart c 0).
 destruct (Operations.same (skipn z c) suffix) eqn:S;[|discriminate].
 destruct (findText _ _) as [i|] eqn:H;[|discriminate].
 destruct (andb _ _) eqn:Guard;[discriminate|].
 intro K. injection K as <-. split;[reflexivity|]. unfold Layout.
 cbn [left token tail body records maths].
 destruct (trimmed math s) as [u U]. fold c in U.
 assert (R:skipn (length c) s=u) by now rewrite U,drop_prefix.
 split;[rewrite R,app_assoc,take_drop;exact U|].
 split;[apply retained_prefix|].
 pose proof (capEnd c S) as B.
 apply DropFormats.values in S.
 destruct (found _ _ _ H) as [a [data [E N]]].
 assert (L:l<=z).
 { destruct (le_choice l z) as [T|T];[exact T|].
   rewrite (@PageSplice.zero_sub _ _ T) in E.
   destruct a,math;discriminate. }
 assert (D:z<=length c) by apply ParserBytes.sub_upper.
 assert (P:c=firstn l c++(a++header math++data)++suffix).
 { rewrite <-E,<-S. unfold selected. rewrite <- (take_drop c l) at 1.
   f_equal. rewrite <- (take_drop (skipn l c) (z-l)) at 1.
   now rewrite <-MergedRanges.skip_sum,(split_order _ _ (proj1 (le_bool _ _) L)). }
 assert (F:length (firstn l c)=l) by (apply keep_length,le_bool;exact (trans L D)).
 set (pre:=firstn l c++a).
 assert (A:length pre=l+i) by (unfold pre;now rewrite length_app,F,N).
 assert (G:c=pre++header math++data++suffix).
 { unfold pre. rewrite <-!app_assoc. now rewrite <-!app_assoc in P. }
 assert (Z:z=length pre+length (header math)+length data).
 { unfold z. rewrite G,!length_app. rewrite !assoc,comm,sub_plus. reflexivity. }
 exists data. rewrite <-A,Z,G,drop_prefix. split;[reflexivity|].
 apply records_inside.
Qed.
Print Assumptions locate_layout.

Lemma found_by_reader s f:find s=Some f ->
 locate (maths f) s=Some f /\ Layout s f.
Proof.
 unfold find. destruct (locate true s) as [a|] eqn:E.
 - intro H. injection H as H. subst a.
   destruct (locate_layout _ _ _ E) as [B L]. now rewrite B.
 - intro H. destruct (locate_layout _ _ _ H) as [B L]. now rewrite B.
Qed.

Theorem both_readers original old now g f :
 proposal original old now=Some (g,f) ->
 locate (maths f) old=Some g /\ locate (maths f) now=Some f /\
 Layout old g /\ Layout now f /\ maths g=maths f /\ token g=token f /\
 original (length (left f)) (length (token f))=Some (length (left g)).
Proof.
 unfold proposal. destruct (find now) as [n|] eqn:N;[|discriminate].
 destruct (original _ _) as [i|] eqn:I;[|discriminate].
 destruct (locate _ _) as [o|] eqn:O;[|discriminate].
 destruct (andb _ _) eqn:E;[|discriminate]. intro H. injection H as -> ->.
 apply andb_iff in E as [A B]. apply eqb_true in A. apply DropFormats.values in B.
 destruct (found_by_reader _ _ N) as [P L].
 destruct (locate_layout _ _ _ O) as [K R]. subst i.
 split;[exact O|]. split;[exact P|]. split;[exact R|]. auto.
Qed.
Theorem outside_envelope original old now g f :
 proposal original old now=Some (g,f) ->
 exists gap data,
 now=body f++gap++header (maths f)++data++suffix++tail f /\
 records f=91::data++[93] /\
 (forall next,let pre:=body f++gap++header (maths f) in
    let revised:=splice now (length pre) (length data) next in
    revised=pre++next++suffix++tail f /\
    splice revised (length pre) (length next) data=now) /\
 splice now (length (left f)) (length (token f)) []=body f++gap++tail f.
Proof.
 intro H. destruct (both_readers _ _ _ _ _ H) as [_ [_ [_ [[S [[gap G] [d [D V]]]] _]]]].
 exists gap,d. split;[now rewrite S,G,D,<-!app_assoc|].
 split;[exact V|]. split.
 - intros next pre revised. unfold revised.
   assert (E:now=pre++d++suffix++tail f) by (unfold pre;now rewrite S,G,D,<-!app_assoc).
   rewrite E,write_exact,write_exact. auto.
 - now rewrite S,write_exact,G,<-app_assoc.
Qed.

Require Import Lineage Pieces Fields.
Definition positions p limit:=fun j w=>ownership (instructions 0 0 p) j w limit.
Theorem cannot_adopt p limit old now f:
 LegacyProgram.find now=Some f ->inserted p (length (left f)) ->
 proposal (positions p limit) old now=None.
Proof.
 intros F I. unfold proposal,positions. rewrite F,(@inserted_span p _ _ limit I). reflexivity.
Qed.
Theorem retained_footer p limit old now g f :
 LegacyProgram.find now=Some f ->
 locate (maths f) old=Some g ->token g=token f ->
 retained p (length (left g)) (length (left f)) (length (token f)) ->
 length (left g)+length (token f)<=limit ->
 proposal (positions p limit) old now=Some (g,f).
Proof.
 intros F O E R L. destruct (found_by_reader _ _ F) as [_ [_ [_ [d [D _]]]]].
 assert (N:length (token f)<>0) by (rewrite D;destruct (maths f);discriminate).
 unfold proposal,positions. rewrite F,O,(kept_span R N L),self_equal,E.
 now rewrite (proj2 (DropFormats.values _ _) eq_refl).
Qed.
Print Assumptions both_readers.
Print Assumptions outside_envelope.
Print Assumptions cannot_adopt.
Print Assumptions retained_footer.
