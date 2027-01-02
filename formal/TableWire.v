From Corelib Require Import Setoids.Setoid.
(* SourceFormat::formatTable emits ASCII padding, two outer pipes and
   one separator between consecutive cells. Reconstruct fields from
   that physical string. The reader has no access to column widths. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Selection Restriction Damage ScopeBoundaries SourceLex ContainerProgram
 MathProgram MathScope SourceBlocks FenceLexer.
Require ImageTarget PublicProgram GridScanProgram CellFieldProgram CellEdges RowIntervals.
Definition strip := GridScanProgram.trimmedField.
Lemma spaces n t:dropWhile horizontal (copies n 32++t)=dropWhile horizontal t.
Proof. induction n;[reflexivity|exact IHn]. Qed.
Lemma reversed n:reverseText (copies n 32)=copies n 32.
Proof.
 induction n;[reflexivity|].
 change (reverseText ([32]++copies n 32)=copies (S n) 32).
 rewrite ImageTarget.back_join,IHn. change (copies n 32++[32]=copies (S n) 32).
 clear. induction n;[reflexivity|]. cbn [copies app]. now rewrite IHn.
Qed.
Lemma right_pad x n:strip (x++copies n 32)=strip x.
Proof.
 unfold strip,GridScanProgram.trimmedField. induction x as [|a xs IH].
 - cbn [app].
   rewrite <- (append_nil (copies n 32)),spaces. reflexivity.
 - cbn [app dropWhile]. destruct (horizontal a) eqn:A;[exact IH|].
   change (reverseText (dropWhile horizontal (reverseText ((a::xs)++copies n 32)))=
           reverseText (dropWhile horizontal (reverseText (a::xs)))).
   now rewrite ImageTarget.back_join,reversed,spaces.
Qed.
Definition pad a b x:=copies (S a) 32++x++copies (S b) 32.
Lemma padding a b x : strip (pad a b x)=strip x.
Proof.
 unfold pad. unfold strip,GridScanProgram.trimmedField at 1. rewrite spaces. apply right_pad.
Qed.
Theorem authored a b listed text:
 strip (pad a b (CellFieldProgram.finish listed text))=CellFieldProgram.finish listed text.
Proof. rewrite padding. apply CellEdges.padding_exact. Qed.
Lemma inside_join x y:Interior x ->Interior y ->Interior (x++y).
Proof. intro I. induction I;intro Y;cbn [app];[exact Y|apply UnitField|apply QuoteField];auto. Qed.
Lemma inside_spaces n:Interior (copies n 32).
Proof. induction n;[constructor|]. apply UnitField;try discriminate;assumption. Qed.
Lemma inside_pad a b x:Interior x -> Interior (pad a b x).
Proof.
 intro H. apply inside_join;[apply inside_spaces|].
 apply inside_join;[assumption|apply inside_spaces].
Qed.
Definition slot (x:Text) a b:=PublicProgram.field true [PublicProgram.Literal x] a b 1.
Lemma physical_column x a b:PublicProgram.padded (slot x a b)=pad a b x++[124].
Proof.
 change (32::copies a 32++(x++[])++copies b 32++32::[124]=pad a b x++[124]).
 rewrite append_nil. unfold pad. rewrite <-!app_assoc. cbn [copies app].
 assert (S:copies b 32++[32]=copies (S b) 32) by (clear;induction b;[reflexivity|cbn [copies app];now rewrite IHb]).
 replace (copies b 32++32::[124]) with ((copies b 32++[32])++[124]) by (rewrite <-app_assoc;reflexivity). now rewrite S.
Qed.
Lemma trailing xs:exists t,124::packFields xs=t++[124].
Proof.
 induction xs as [|x xs [t T]];[now exists []|].
 exists (124::x++t). cbn [packFields app]. now rewrite T,<-app_assoc.
Qed.
Lemma framed xs:trim (124::packFields xs)=124::packFields xs.
Proof.
 change (reverseText (leftTrim (reverseText (124::packFields xs)))=124::packFields xs).
 destruct (trailing xs) as [t ->]. rewrite ImageTarget.back_join.
 change (reverseText (reverseText [124]++reverseText t)=t++[124]).
 now rewrite <-ImageTarget.back_join,ImageTarget.back_twice.
Qed.
Lemma fields xs:forall prefix,
 map (fieldText (prefix++packFields xs)) (layoutFields 0 (length prefix) xs)=map strip xs.
Proof.
 induction xs as [|x xs IH];intro prefix;[reflexivity|].
 cbn [layoutFields map packFields Nat.add]. f_equal.
 - unfold fieldText. cbn [first stop]. rewrite Restriction.cancel_end.
   change (strip (selected (prefix++x++124::packFields xs) (length prefix) (length x))=strip x).
   now rewrite copy_exact.
 - specialize (IH (prefix++x++[124])). rewrite !length_app,<-!app_assoc in IH.
   cbn [app length] in IH. rewrite (comm (length x) 1),<-plus_n_Sm,(comm (length prefix) (length x)) in IH.
   exact IH.
Qed.
Theorem column_positions n xs:xs<>[] ->length xs=n ->enclosed xs ->
 columnsOf n (124::packFields xs)=map strip xs.
Proof.
 intros N <- E. unfold columnsOf. rewrite framed.
 change (pipeIn (124::packFields xs)) with true. cbn iota.
 unfold openTail at 1;cbn [headIs Nat.eqb andb negb].
 change (splitFields (124::packFields xs)) with (rawFields 0 1 1 (packFields xs)).
 destruct xs as [|x xs];[contradiction|].
 rewrite required_edges by exact E. exact (fields (x::xs) [124]).
Qed.

(* A divider has no declared arity. Derive it by running columnsOf 0,
   including the rich fallback, on the writer's actual divider. *)
Definition Spec:=(nat*bool*bool)%type.
Definition measure (c:Spec):Spec:=let '(n,l,r):=c in (S n,l,r).
Definition alignment (c:Spec):=let '(_,l,r):=c in
 if l then if r then Middle else Left else if r then Right else Default.
Definition dash (flag:bool):=if flag then 58 else 45.
Definition rule (c:Spec):Text:=let '(n,l,r):=c in
 dash l::copies (S n) 45++[dash r].
Definition divider cs:=124::flat_map PublicProgram.bar (map measure cs).
Lemma bars cs:divider cs=124::packFields (map rule cs).
Proof.
 unfold divider. f_equal. induction cs as [|[[n l] r] t IH];[reflexivity|].
 cbn [map flat_map packFields]. rewrite IH.
 cbn [measure PublicProgram.bar rule dash app]. now rewrite <-!app_assoc.
Qed.
Lemma run_copies n t:equalRun 45 t=0 ->equalRun 45 (copies n 45++t)=n.
Proof. intro H. induction n;[exact H|]. change (S (equalRun 45 (copies n 45++t))=S n). now rewrite IHn. Qed.
Lemma skip_copies n t:skipn n (copies n 45++t)=t.
Proof. induction n;[reflexivity|exact IHn]. Qed.
Lemma rule_exact c:columnRule (rule c)=Some (alignment c).
Proof.
 destruct c as [[n l] r].
 assert (E:forall m, equalRun 45 (copies m 45++[45])=S m).
 { induction m;[reflexivity|]. change (S (equalRun 45 (copies m 45++[45]))=S (S m)). now rewrite IHm. }
 assert (F:forall m,skipn (S m) (copies m 45++[45])=[]).
 { induction m;[reflexivity|exact IHm]. }
 destruct l,r;unfold columnRule;cbv zeta;cbn [rule alignment headIs skipn dash Nat.eqb].
 all:cbn [equalRun Nat.eqb].
 all:rewrite ?E,?F,?run_copies by reflexivity.
 all:rewrite ?skip_copies,?F;cbn [skipn copies app];rewrite ?skip_copies,?F;reflexivity.
Qed.
Lemma unpad a t z: horizontal a=false ->horizontal z=false -> strip (a::t++[z])=a::t++[z].
Proof.
 intros A Z. unfold strip,GridScanProgram.trimmedField. cbn [dropWhile]. rewrite A.
 rewrite <- (ImageTarget.back_twice (a::t++[z])) at 2. f_equal.
 change (dropWhile horizontal (reverseText ((a::t)++[z]))=reverseText ((a::t)++[z])).
 rewrite ImageTarget.back_join. change (dropWhile horizontal (z::reverseText (a::t))=z::reverseText (a::t)).
 cbn [dropWhile]. now rewrite Z.
Qed.
Lemma inside_rule c:Interior (rule c).
Proof.
 destruct c as [[n l] r]. apply UnitField;try (destruct l;discriminate).
 apply inside_join.
 - generalize (S n). induction n0;[constructor|apply UnitField;try discriminate;assumption].
 - apply UnitField;try (destruct r;discriminate);constructor.
Qed.
Lemma dash_plain c t n:
 hideBars (S n) (dash c::t)=dash c::hideBars n t.
Proof. destruct c;reflexivity. Qed.
Lemma visible_rule cs:forall n,
 hideBars n (124::packFields (map rule cs))=124::packFields (map rule cs).
Proof.
 induction cs as [|[[m l] r] cs IH];intros [|n];try reflexivity.
 - destruct n;reflexivity.
 -
 change (124::hideBars n (dash l::(copies (S m) 45++[dash r])++124::packFields (map rule cs))=
   124::dash l::(copies (S m) 45++[dash r])++124::packFields (map rule cs)).
 rewrite <-app_assoc. f_equal. destruct n;[reflexivity|].
 rewrite dash_plain. f_equal.
 generalize (S m). intro k. revert n. induction k;intros [|n];try reflexivity.
   + cbn [copies app]. rewrite dash_plain. now rewrite IH.
   + change (45::hideBars n (copies k 45++[dash r]++124::packFields (map rule cs))=
          45::copies k 45++[dash r]++124::packFields (map rule cs)). now rewrite IHk.
Qed.
Theorem divider_shape cs:ruleColumns (columnsOf 0 (divider cs))=
 match cs with []=>None | _=>Some (map alignment cs) end.
Proof.
 rewrite bars. unfold columnsOf. rewrite framed.
 change (pipeIn (124::packFields (map rule cs))) with true. cbn iota.
 unfold openTail at 1;cbn [headIs Nat.eqb andb negb].
 unfold gridChoice. rewrite visible_rule.
 change (splitFields (124::packFields (map rule cs))) with
    (rawFields 0 1 1 (packFields (map rule cs))).
 assert (A:enclosed (map rule cs)).
 { induction cs;[exact I|exact (conj (inside_rule _) IHcs)]. }
 rewrite physical_fields by assumption.
 destruct cs as [|c cs];[reflexivity|].
 change (ruleColumns (map (fieldText (124::packFields (map rule (c::cs))))
   (layoutFields 0 1 (map rule (c::cs))))=Some (map alignment (c::cs))).
 pose proof (fields (map rule (c::cs)) [124]) as J. cbn [app length] in J. rewrite J. clear J.
 clear A. generalize (c::cs). intro specs. induction specs as [|c0 specs IH];[reflexivity|].
 clear c cs. rename c0 into c.
 cbn [map ruleColumns]. rewrite IH.
 assert (R:strip (rule c)=rule c) by (destruct c as [[w l] r];apply unpad;now destruct l,r).
 rewrite R,rule_exact. reflexivity.
Qed.
Print Assumptions authored.
Print Assumptions column_positions.
Print Assumptions divider_shape.
