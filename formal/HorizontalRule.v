(* One row in the rendered document owns a single paragraph separator.
   It need not occupy one source unit. Keep the two coordinate systems
   apart even when the two prefixes happen to have the same length. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Native Operations NativeEdit Balance Damage BreakProgram BreakOwnership RuleProgram
 PaintPassProgram MarkerPaint SourceBlocks StringEditor MarkdownGrammar.

Theorem adjacent_cut back a z before after size left right next valid table empty sep :
 let p:=if back:bool then left else right in
 let action:=adjacent back a z before after size left right next valid table empty sep in
 validCut size sep action /\
 match action with
 | Erase i j=>i=p /\ j=next p /\ valid p=true /\ table p=false /\ empty p=true /\
              (if back then a=true /\ before=true else z=true /\ after=true)
 | Hold=>reaches back a z before after=true
 | BreakProgram.Pass=>reaches back a z before after=false
 end.
Proof.
 intros p action. unfold action,adjacent. fold p.
 destruct (reaches _ _ _ _ _) eqn:R;[|split;[exact I|reflexivity]].
 destruct (andb _ (owned _ _ _ _ _)) eqn:O;[|split;[exact I|reflexivity]].
 unfold owned in O. apply andb_iff in O. destruct O as [A B].
 apply andb_iff in A. destruct A as [V T].
 apply andb_iff in B. destruct B as [B S].
 apply andb_iff in B. destruct B as [B E].
 apply andb_iff in B. destruct B as [L N].
 apply eqb_true in N. apply le_bool in L.
 assert (U:p+1=Datatypes.S p) by (clear;clearbody p;induction p;cbn;congruence).
 cbn [validCut]. split.
 - split;[exact L|]. split;[exact S|congruence].
 - assert (F:table p=false) by (destruct (table p);[discriminate|reflexivity]).
   repeat split;try assumption. unfold reaches in R;destruct back;apply andb_iff in R;exact R.
Qed.

(* An enabled rule always takes priority, including over the terminal
   blank guard. This states progress as well as safety. *)
Theorem erase_both back a z before after size left right next valid table empty sep fallback :
 let p:=if back:bool then left else right in
 (if back then a=true /\ before=true else z=true /\ after=true) ->
 valid p=true -> table p=false -> p<size -> next p=S p -> empty p=true -> sep p=true ->
 RuleProgram.dispatch false (adjacent back a z before after size left right next valid table empty sep)
                       fallback=Erase p (S p).
Proof.
 intros p H V T L N E S0.
 assert (R:reaches back a z before after=true).
 { unfold reaches. destruct back;apply andb_iff;assumption. }
 assert (U:p+1=S p) by (clear;clearbody p;induction p;cbn;congruence).
 apply le_bool in L. unfold adjacent,owned,Nat.ltb. rewrite R. fold p.
 rewrite V,T,L,N,U,E,S0.
 assert (I:Nat.eqb (S p) (S p)=true) by (clear;clearbody p;induction p;auto).
 now rewrite I.
Qed.

Inductive Landing (back:bool) : list (bool*nat*nat)->nat->Prop :=
 | stop_here p n t : Landing back ((false,p,n)::t) (p+if back then n-1 else 0)
 | skip_rule p n t i : Landing back t i -> Landing back ((true,p,n)::t) i.
Lemma first_nonrule back rows i : seek rows back=Some i -> Landing back rows i.
Proof.
 induction rows as [|[[b p] n] t IH];[discriminate|].
 destruct b;cbn [seek];intro H.
 - constructor. now apply IH.
 - injection H as H. subst. constructor.
Qed.
Theorem caret_target back left right i : insertion back left right=Some i ->
 Landing back (if back then left else right) i \/
 (seek (if back then left else right) back=None /\
  Landing (negb back) (if negb back then left else right) i).
Proof.
 unfold insertion. destruct (seek _ back) eqn:H.
 - intro K. injection K as K. subst. left. now apply first_nonrule.
 - intro K. right. split;[reflexivity|]. now apply first_nonrule.
Qed.

Theorem canonical_read :
 map form (MarkdownGrammar.sourceBlocks (asString ruleText))=[Rule] /\
 thematic ruleText=true /\ setext ruleText=2 /\ widthPercent=100.
Proof. repeat split;reflexivity. Qed.

(* The same emitted line can be consumed as an underline. Do not
   transfer a standalone claim across a context boundary. *)
Theorem underline p q tail :
 ordinary p=true -> ordinary q=true -> headerShape p q=None ->
 SourceLex.blank (wire p)=false -> payload q=ruleText ->
 blocks [] (p::q::tail)=entry p (Heading 2) (payload p)::entry q Hidden []::blocks [] tail.
Proof.
 intros A B H L T. cbn [blocks]. now rewrite H,A,B,L,T.
Qed.

(* The canonical marker itself can always be cut without bisecting a
   surrogate pair or CRLF, even beside malformed UTF-16. *)
Lemma marker_seams (l r:Text) :
 let src:=l++ruleText++r in
 Native.seam src (length l)=true /\ Native.seam src (length l+length ruleText)=true.
Proof.
 intros src. unfold Native.seam,src,Native.get.
 split.
 - rewrite length_app,not_beyond_start,drop_prefix.
   destruct (high _), (Nat.eqb _ 13), (Nat.eqb _ 0), (Nat.eqb _ (length l+_));reflexivity.
 - rewrite app_assoc,length_app, length_app,not_beyond_start.
   assert (P:length l+length ruleText-1=length l+2).
   { change (length l+3-1=length l+2). rewrite <-plus_n_Sm. destruct (length l+2);reflexivity. }
   rewrite P, <-app_assoc.
   assert (D:forall (pre:Text), skipn (length pre+2) (pre++ruleText++r)=45::r).
   { induction pre;cbn;auto. }
   rewrite D. destruct (Nat.eqb _ 0), (Nat.eqb _ (_+length r));reflexivity.
Qed.
Theorem remove_marker (l r:Text) :
 let s:=l++ruleText++r in
 let plan:=Change l ruleText [] (Tail r) in
 submitAll s 0 plan (Some (0,[]))=Some (l++r) /\
 splice (l++r) (length l) 0 ruleText=s.
Proof.
 intros s plan. destruct (marker_seams l r) as [A B]. split.
 - exact (native_all_edits plan (conj A (conj B I))).
 - apply empty_owner.
Qed.

Theorem restore_format {A:Type} (observed saved:A) diff :
 (diff=false -> observed=saved) -> preserve diff observed saved=saved.
Proof. destruct diff;cbn;auto. Qed.

Definition applyCut (s:Text) action :=
 match action with Erase i j=>splice s i (j-i) [] | _=>s end.

(* Both the caret block and its neighbours are Qt observations. The
   direction chooses a neighbour, never a source offset. *)
Theorem delete_undo (l r:Text) back a z before after left right next valid table empty sep fallback :
 let p:=if back:bool then left else right in
 let s:=l++[8233]++r in
 (if back then a=true /\ before=true else z=true /\ after=true) ->
 p=length l -> valid p=true -> table p=false -> next p=S p -> empty p=true -> sep p=true ->
 let cut:=RuleProgram.dispatch false
   (adjacent back a z before after (length s) left right next valid table empty sep) fallback in
 let result:=applyCut s cut in
 result=l++r /\ splice result p 0 [8233]=s /\ applyCut (splice result p 0 [8233]) cut=result.
Proof.
 intros p s H P V T N E G cut result.
 assert (L:p<length s).
 { rewrite P. unfold s. clear. induction l;cbn;[apply le_n_S,le_0_n|now apply le_n_S]. }
 assert (C:cut=Erase p (S p)) by
  (exact (erase_both back a z before after (length s) left right next valid table empty sep fallback H V T L N E G)).
 assert (D:S p-p=1) by (clear;clearbody p;induction p;cbn;auto).
 assert (R:result=l++r).
 { unfold result. rewrite C. cbn [applyCut]. rewrite D,P. exact (write_exact l [8233] r []). }
 split;[exact R|].
 assert (U:splice result p 0 [8233]=s) by (rewrite R,P;apply empty_owner).
 split;[exact U|now rewrite U].
Qed.

Theorem native_rule {A} (layout:PaintPassProgram.Pass->list A) dx box cursor :
 map form (MarkdownGrammar.sourceBlocks (asString ruleText))=[Rule] /\ widthPercent=100 /\
 present layout (bodyPass dx box cursor)=layout (drawAt dx box cursor).
Proof. split;[exact (proj1 canonical_read)|]. split;[reflexivity|apply single_presentation]. Qed.

Print Assumptions adjacent_cut.
Print Assumptions delete_undo.
Print Assumptions remove_marker.
Print Assumptions native_rule.
