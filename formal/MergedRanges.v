(* OriginRuns as a pointwise sequence. Retention is a property of an
   original occurrence, not equality of its displayed value. Use any A,
   e.g. a UTF-16 unit paired with its immutable buffer and offset. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations NativeEdit Rank Balance StringEditor
 Restriction RefHistoryProgram RefHistory SeriesProgram.
Set Implicit Arguments.
Section Cuts.
Variable A:Type.
Fixpoint denotes (xs:list (option A)) (doc:list A) :=
 match xs,doc with
 | [],[]=>True
 | Some a::tail,b::rest=>a=b /\ denotes tail rest
 | None::tail,_::rest=>denotes tail rest
 | _,_=>False end.
Lemma same_size xs doc : denotes xs doc -> length xs=length doc.
Proof.
 revert doc. induction xs as [|[x|] xs IH];intros [|y doc] H;cbn in *;
 try contradiction;auto; f_equal;apply IH;tauto.
Qed.
Lemma original doc : denotes (map (@Some A) doc) doc.
Proof. induction doc;cbn;auto. Qed.
Lemma inserted doc : denotes (holes (length doc)) doc.
Proof. induction doc;cbn;auto. Qed.
Lemma joined a b x y : denotes a x -> denotes b y -> denotes (a++b) (x++y).
Proof.
 revert x. induction a as [|[v|] a IH];intros [|t x] D E;cbn in *;
 try contradiction;intuition.
Qed.
Lemma split_at xs left right :
 denotes xs (left++right) ->
 denotes (firstn (length left) xs) left /\ denotes (skipn (length left) xs) right.
Proof.
 revert xs. induction left as [|v more IH];intros xs D;[now split|].
 destruct xs as [|[x|] tail];cbn in *;try contradiction.
 - destruct D as [-> T]. specialize (IH tail T). tauto.
 - exact (IH tail D).
Qed.
Lemma skip_sum {B:Type} n m (xs:list B) : skipn (n+m) xs=skipn m (skipn n xs).
Proof.
 revert xs. induction n;intros xs;[reflexivity|].
 destruct xs;[destruct m;reflexivity|apply IHn].
Qed.
Theorem record_exact xs left old new right :
 denotes xs (left++old++right) ->
 exists kept, recordCut (Some xs) (length left) (length old) (length new)
   (length (left++new++right))=Some kept /\ denotes kept (left++new++right).
Proof.
 intro D. pose proof (same_size xs _ D) as L.
 destruct (split_at xs left (old++right) D) as [P S].
 destruct (split_at _ old right S) as [_ R].
 unfold recordCut,badReceipt. rewrite L,!length_app,cancel_middle.
 assert (E:forall x y z,x+z+y=x+(y+z)).
 { intros. rewrite <-assoc,(comm z). reflexivity. }
 rewrite E,self_equal,assoc,not_beyond_start.
 cbn [orb negb]. eexists. split;[reflexivity|].
 rewrite skip_sum. apply joined;[assumption|]. now apply joined;[apply inserted|].
Qed.
Inductive edits : list A -> option (list (option A)) -> list A -> option (list (option A)) -> Prop :=
 | start : forall d k, edits d k d k
 | change : forall d k l x r y marks, edits d k (l++x++r) marks ->
   edits d k (l++y++r)
    (recordCut marks (length l) (length x) (length y) (length (l++y++r))).
Theorem coalesced d k current result :
 edits d k current result -> forall xs, k=Some xs -> denotes xs d ->
 exists final,result=Some final /\ denotes final current.
Proof.
 intro E. induction E;intros xs K D.
 - exists xs;auto.
 - destruct (IHE _ K D) as [ys [-> H]]. now apply record_exact.
Qed.
Theorem seed left old new right :
 beginCuts (left++old++right:list A) (length (left++new++right)) (length old) (length new)=
 Some (map (@Some A) (left++old++right)).
Proof.
 unfold beginCuts. rewrite !length_app,cancel_middle,<-assoc,(comm (length right)),self_equal. reflexivity.
Qed.
End Cuts.

(* The input here is the ordered run map, with arbitrary edits on each
   side of each survivor. The source of every gap is the target document. *)
Inductive Chain :=
 | Last (old new:Text)
 | Next (old new same:Text) (more:Chain).
Fixpoint units side q : Text :=
 match q with
 | Last a b=>if (side:bool) then b else a
 | Next a b c rest=>(if side then b else a)++c++units side rest end.
Fixpoint runs x y q :=
 match q with
 | Last _ _=>[]
 | Next a b c rest=>let i:=x+length a in let j:=y+length b in
   survivor i j (length c)::runs (i+length c) (j+length c) rest end.
Lemma gap_exact pre old new suffix rest :
 applyGap (pre++new++suffix) (pre++old++rest) (length pre) (length old) (length new)=
 pre++new++rest.
Proof.
 unfold applyGap,selectSpan. rewrite read_after,read_prefix. apply write_exact.
Qed.
Lemma last_gap pre a b :
 applyGap (pre++b) (pre++a) (length pre) (length a) (length b)=pre++b.
Proof.
 pose proof (gap_exact pre a b [] []) as H.
 assert (N:forall x:Text,x++[]=x) by (intro x;induction x;cbn;congruence).
 now rewrite !N in H.
Qed.
Theorem runs_exact q : forall x y pre (redo:bool),
 length pre=(if redo then y else x) ->
 replayRuns redo (pre++units redo q) (pre++units (negb redo) q)
  (x+length (units false q)) (y+length (units true q)) x y (runs x y q)=pre++units redo q.
Proof.
 induction q as [a b|a b c q IH];intros x y pre [] H;subst;
 cbn [replayRuns replayGap runs units negb];rewrite !sub_plus.
 - apply last_gap.
 - apply last_gap.
 - rewrite gap_exact,!length_app,!assoc.
   rewrite !(app_assoc pre b),!(app_assoc (pre++b) c).
   apply IH. now rewrite !length_app.
 - rewrite gap_exact,!length_app,!assoc.
   rewrite !(app_assoc pre a),!(app_assoc (pre++a) c).
   apply IH. now rewrite !length_app.
Qed.
Theorem both_directions q redo :
 replayDenied true redo (length (units false q)) (length (units true q))
 (length (units (negb redo) q)) (length (units redo q))=false /\
 replayRuns redo (units redo q) (units (negb redo) q)
    (length (units false q)) (length (units true q)) 0 0 (runs 0 0 q)=units redo q.
Proof.
 split;[destruct redo;unfold replayDenied;cbn [negb];now rewrite !self_equal|].
 apply (runs_exact q 0 0 [] redo). now destruct redo.
Qed.
Print Assumptions coalesced.
Print Assumptions both_directions.
