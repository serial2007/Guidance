(* The Guidance dialect is a total grammar, including damaged input.
   This module has no Editor, display, observation or edit parameters.
   The judgments below describe a derivation separately from the scanner. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender StringEditor ContainerProgram ContainerRepairProgram
  ScopeNative Scopes ScopeBoundaries SourceLex SourceMarkup SourceBlocks
  SourceLayers SourceEffects InlineProgram MathKernel MathProgram Rank RowIntervals.
Open Scope md_scope.

(* The first eligible branch owns the input prefix. *)
Inductive Starts : Lead -> nat -> nat -> Prop :=
 | Newline y : Starts LineStart 10 y
 | Tag y : Starts HtmlStart 60 y
 | Ticks y : Starts CodeStart 96 y
 | Image : Starts ImageStart 33 91
 | Link y : Starts LabelStart 91 y
 | URL : Starts DestinationStart 93 40
 | Math x y : openMath x y=true -> Starts MathStart x y
 | Escape y : Starts EscapeStart 92 y
 | Emphasis x y : punctuation x=true -> Starts EmphasisStart x y
 | Pipe y : Starts FieldEdge 124 y
 | Ordinary x y : Starts PlainUnit x y.

Definition priority :=
 LineStart::HtmlStart::CodeStart::ImageStart::LabelStart::DestinationStart::
 MathStart::EscapeStart::EmphasisStart::FieldEdge::PlainUnit::[].
Definition admits h c following :=
 match h with
 | LineStart=>Nat.eqb c 10
 | HtmlStart=>Nat.eqb c 60
 | CodeStart=>Nat.eqb c 96
 | ImageStart=>andb (Nat.eqb c 33) (Nat.eqb following 91)
 | LabelStart=>Nat.eqb c 91
 | DestinationStart=>andb (Nat.eqb c 93) (Nat.eqb following 40)
 | MathStart=>openMath c following
 | EscapeStart=>Nat.eqb c 92
 | EmphasisStart=>InlineProgram.punctuation c
 | FieldEdge=>Nat.eqb c 124
 | PlainUnit=>true
 end.
Fixpoint choose order c following :=
 match order with
 | []=>PlainUnit
 | h::rest=>if admits h c following then h else choose rest c following
 end.
Theorem first_applicable c following :
 leading c following (openMath c following)=choose priority c following.
Proof. reflexivity. Qed.

Theorem winning_prefix earlier handler later c following :
 priority=earlier++handler::later ->
 any (fun h=>admits h c following) earlier=false ->
 admits handler c following=true ->
 leading c following (openMath c following)=handler.
Proof.
 intros H N A. rewrite first_applicable,H. clear H.
 induction earlier as [|h t IH].
 - cbn [app choose]. now rewrite A.
 - cbn [any] in N. cbn [app choose]. destruct (admits h c following);
     [discriminate|exact (IH N)].
Qed.
Theorem math_before_escape c next :
 openMath c next=true -> leading c next (openMath c next)=MathStart.
Proof.
 intro M. rewrite M. unfold openMath in M.
 destruct (Nat.eqb c 36) eqn:D.
 - apply eqb_true in D. subst;reflexivity.
 - destruct (Nat.eqb c 92) eqn:B;[|discriminate].
   apply eqb_true in B. subst;reflexivity.
Qed.
Theorem escaped_bar_is_data tail prior refs :
 op (nextToken refs prior (92::124::tail))=TextRun [124] /\
 width (nextToken refs prior (92::124::tail))=2.
Proof. now split. Qed.
Theorem owns_every_unit refs s :
 flat_map slice (tokens refs s)=s.
Proof. apply lex_exact. Qed.
Theorem first_token_progress c tail refs prior :
 exists k, tokenWidth (c::tail) (nextToken refs prior (c::tail))=S k.
Proof. apply width_progress. Qed.

(* A lexer rule consumes a nonempty physical slice, never a caller
   supplied token. The remainder must also have a derivation. *)
Inductive Lexes refs : option nat -> Text -> list Token -> Prop :=
 | LexEnd prior : Lexes refs prior [] []
 | LexStep prior c tail ts :
   let rule:=nextToken refs prior (c::tail) in
   let k:=tokenWidth (c::tail) rule in
   let front:=firstn k (c::tail) in
   Lexes refs (Some (peek (reverseText front))) (skipn k (c::tail)) ts ->
   Lexes refs prior (c::tail) (tokenAt front (op rule)::ts).
Lemma fewer k (input:Text) : length (skipn k input)<=length input.
Proof.
 revert input;induction k;intros [|x xs];try apply le_n;try exact (le_n _).
 cbn [skipn length]. apply le_S,IHk.
Qed.
Lemma lexer_complete refs fuel : forall s prior,
 length s<=fuel -> Lexes refs prior s (lex fuel refs prior s).
Proof.
 induction fuel;intros [|c tail] prior H;try apply LexEnd;try solve [inversion H].
 cbn [lex]. apply LexStep.
 destruct (width_progress c tail (width (nextToken refs prior (c::tail)))) as [k K].
 unfold tokenWidth in *. rewrite K. apply IHfuel.
 exact (@Rank.trans _ _ _ (fewer k tail) (le_S_n _ _ H)).
Qed.
Theorem lexical_cover refs s :
 Lexes refs None s (tokens refs s) /\ flat_map slice (tokens refs s)=s.
Proof. split;[apply lexer_complete;apply le_n|apply lex_exact]. Qed.
Lemma lexical_unique refs prior s first :
 Lexes refs prior s first -> forall second, Lexes refs prior s second -> first=second.
Proof.
 intro derivation. induction derivation;intros other D;inversion D;subst;[reflexivity|].
 f_equal. now apply IHderivation.
Qed.

(* Ordered block grammar. Continuation in an existing table precedes
   a new header, then a setext pair, then the one-line alternatives.
   The non-ordinary role of a fence excludes all three competing rules. *)
Definition bodyFields a p:=if isEmpty a then None else dataFields a p.
(* The same header and physical tail must survive both an arity error
   and its repair. In particular the next valid row cannot become orphaned. *)
Theorem row_isolation a p suffix :
 isEmpty a=false -> ordinary p=true -> continuesGrid p=true ->
 let fs:=columnsOf (length a) (payload p) in
 ScopeProgram.fieldCount (length a) (length fs) (trailingEmpty (trim (payload p)))=false ->
 ScopeProgram.repairRow (length fs) (headIs (Nat.eqb 124) (trim (payload p)))=true ->
 SourceBlocks.blocks a (p::suffix)=entry p (TableFault a) []::SourceBlocks.blocks a suffix /\
 (forall refs, independent refs (entry p (TableFault a) [])=
    [part (Outer (TableFault a) (prefix p) (ancestors p)) (wire p) [] false true true false 0]).
Proof.
 intros A B C fs F R. unfold fs in F,R.
 cbn [SourceBlocks.blocks]. rewrite A. unfold dataFields. rewrite B,C. cbn [andb]. rewrite F,R. now split.
Qed.
Theorem repair_rejoins a p q suffix fields :
 bodyFields a p=Some (TableFault a) ->
 bodyFields a q=Some (TableRow false a fields) ->
 SourceBlocks.blocks a (p::q::suffix)=
   entry p (TableFault a) []::entry q (TableRow false a fields) []::SourceBlocks.blocks a suffix /\
 SourceBlocks.blocks a (q::suffix)=entry q (TableRow false a fields) []::SourceBlocks.blocks a suffix.
Proof.
 intros P Q. cbn [SourceBlocks.blocks]. fold (bodyFields a p) (bodyFields a q).
 rewrite P,Q. now split.
Qed.
Definition underline p q :=
 andb (andb (ordinary p) (ordinary q))
      (andb (negb (blank (wire p))) (Nat.ltb 0 (setext (payload q)))).
Inductive Groups : list Alignment -> list Physical -> list Line -> Prop :=
 | Done a : Groups a [] []
 | Data a p ps owner tail :
     bodyFields a p=Some owner -> Groups a ps tail ->
     Groups a (p::ps) (entry p owner []::tail)
 | Header a p q ps widths fs tail :
     bodyFields a p=None -> headerShape p q=Some (widths,fs) ->
     Groups widths ps tail ->
     Groups a (p::q::ps) (entry p (TableRow true widths fs) []::
        entry q (TableRule widths) []::tail)
 | Underline a p q ps tail :
     bodyFields a p=None -> headerShape p q=None -> underline p q=true ->
     Groups [] ps tail ->
     Groups a (p::q::ps) (entry p (Heading (setext (payload q))) (payload p)::
        entry q Hidden []::tail)
 | Single a p q ps tail :
     bodyFields a p=None -> headerShape p q=None -> underline p q=false ->
     Groups [] (q::ps) tail -> Groups a (p::q::ps) (single p::tail)
 | Last a p : bodyFields a p=None -> Groups a [p] [single p].

Lemma group_complete : forall ps a, Groups a ps (SourceBlocks.blocks a ps).
Proof.
 fix IH 1. intros [|p ps] a;[constructor|].
 cbn [SourceBlocks.blocks]. fold (bodyFields a p).
 destruct (bodyFields a p) as [fs|] eqn:F;[eapply Data;[exact F|apply IH]|].
 pose proof (IH ps []) as SingleRest. destruct ps as [|q rest];[now apply Last|].
 destruct (headerShape p q) as [[widths fs]|] eqn:H.
 - eapply Header;[exact F|exact H|apply IH].
 - fold (underline p q). destruct (underline p q) eqn:U.
   + eapply Underline;[exact F|exact H|exact U|apply IH].
   + eapply Single;[exact F|exact H|exact U|exact SingleRest].
Qed.
Theorem group_sound a ps ls : Groups a ps ls -> SourceBlocks.blocks a ps=ls.
Proof.
 intro D. induction D;[reflexivity|..];
 cbn [SourceBlocks.blocks];fold (bodyFields a p);rewrite H;try rewrite H0;
 try (fold (underline p q);rewrite H1);try congruence.
 f_equal. exact IHD.
Qed.
Definition spelling (l:Line) := wire (physicalLine l).
Lemma single_spelling p : spelling (single p)=wire p.
Proof.
 unfold single,ordinaryLine. destruct (roleAt p);try reflexivity.
 repeat match goal with
 | |-context [if ?v then _ else _]=>destruct v
 | |-context [match taskBox ?v with _=>_ end]=>destruct (taskBox v) as [[f label]|]
 end;reflexivity.
Qed.
Theorem grouped_coverage a ps ls : Groups a ps ls -> map spelling ls=map wire ps.
Proof.
 intro D. induction D;cbn [map];try rewrite single_spelling;try rewrite IHD;reflexivity.
Qed.


Theorem admitted h c following : admits h c following=true <-> Starts h c following.
Proof.
 split.
 - destruct h;cbn [admits];intro H;
   try (apply eqb_true in H;subst;constructor;fail);
   try (constructor;assumption).
   all: destruct (Nat.eqb c _) eqn:E;[|discriminate];
    apply eqb_true in E;apply eqb_true in H;subst;constructor.
 - intro H. inversion H;subst;cbn [admits];auto.
Qed.

(* Physical ownership is conserved by every intermediate pass. In
   particular, reference definitions, setext and table rules are not
   rendered as text but their exact source is retained. *)
Lemma parents_cover rs : forall ctx,
 map wire (physicalRows ctx rs)=map original rs.
Proof. induction rs;intro;[reflexivity|]. cbn [physicalRows wire map]. now rewrite IHrs. Qed.
Lemma roles_cover rs : forall ctx,
 map original (decideRows horizontal ctx rs)=rs.
Proof.
 induction rs as [|x xs IH];intro ctx;[reflexivity|].
 cbn [decideRows]. destruct (kind (ContainerProgram.scan ctx x));
 try destruct (fastClose _ _ _);cbn [map original];now rewrite IH.
Qed.
Lemma protected_cover ls : forall old n,
 map spelling (protectSpans old n ls)=map spelling ls.
Proof.
 induction ls as [|l rest IH];intros old [|n];try reflexivity.
 - cbn [protectSpans map]. rewrite IH. f_equal.
   repeat match goal with |-context [if ?t then _ else _]=>destruct t end; reflexivity.
 - cbn [protectSpans map]. now rewrite IH.
Qed.
Lemma extent_cover ls : forall acc k hs tail,
 labelExtent acc ls=Some (k,hs,tail) ->
 map spelling ls=map spelling hs++map spelling tail.
Proof.
 induction ls as [|l rest IH];intros acc k hs tail E;[discriminate|].
 cbn [labelExtent] in E. destruct (paragraph l);[|discriminate].
 destruct (referenceHead _) eqn:K;[inversion E;reflexivity|].
 destruct (any _ _);[discriminate|].
 destruct (labelExtent _ rest) as [[[key lines] remain]|] eqn:V;[|discriminate].
 inversion E;subst. cbn [map app]. f_equal. eapply IH;exact V.
Qed.
Lemma candidate_cover l rest k hs tail :
 candidate l rest=Some (k,hs,tail) ->
 map spelling rest=map spelling hs++map spelling tail.
Proof.
 unfold candidate. destruct (andb _ _);[|discriminate].
 destruct (referenceHead _);[intro E;inversion E;reflexivity|].
 destruct (any _ _);[discriminate|]. apply extent_cover.
Qed.


Lemma definition_cover fuel : forall ls,
 map spelling (definitions fuel ls)=map spelling ls.
Proof.
 induction fuel as [|n IH];intros [|l rest];try reflexivity.
 cbn [definitions]. destruct (candidate l rest) as [[[[label initial] heads] tail]|] eqn:E.
 2: cbn [map];now rewrite IH.
 cbn [map]. rewrite (candidate_cover _ _ _ _ _ E).
 destruct initial as [|c cs].
 - destruct tail as [|x xs].
   + cbn [blank leftTrim dropWhile isEmpty map]. rewrite RowIntervals.map_join,IH. reflexivity.
   + destruct (andb _ _) eqn:nextLine.
     * destruct (blank (trim (contents x))) eqn:T.
       -- cbn [map]. rewrite RowIntervals.map_join,IH;reflexivity.
       -- destruct xs as [|p ps].
          ++ cbn [map]. rewrite !RowIntervals.map_join,IH;reflexivity.
          ++ destruct (andb (paragraph p) (titleLine (contents p)));cbn [map];rewrite !RowIntervals.map_join,IH;reflexivity.
     * cbn [blank leftTrim dropWhile isEmpty map]. rewrite RowIntervals.map_join,IH;reflexivity.
 - destruct (blank (c::cs)).
   + cbn [map]. rewrite RowIntervals.map_join,IH;reflexivity.
   + destruct tail as [|p ps].
     * cbn [map app]. rewrite RowIntervals.map_join,IH;reflexivity.
     * destruct (andb (paragraph p) (titleLine (contents p)));cbn [map app];rewrite !RowIntervals.map_join;cbn [map];rewrite IH;reflexivity.
Qed.

(* The grammar has no implicit characters. Only projection adds an
   editable row to an adjacent opening and closing delimiter. *)
Definition classifiedSource (s:string) := decideRows horizontal beginScope (physical (units s)).
Definition sourceBlocks (s:string) :=
 let ls:=SourceBlocks.blocks [] (physicalRows beginScope (classifiedSource s)) in
 definitions (length ls) (protectSpans false 0 ls).
Theorem source_rows_intact s : map spelling (sourceBlocks s)=physical (units s).
Proof.
 unfold sourceBlocks,classifiedSource.
 rewrite definition_cover,protected_cover,(grouped_coverage _ _ _ (group_complete _ _)).
 now rewrite parents_cover,roles_cover.
Qed.
Theorem exact_document s : physicalText (map spelling (sourceBlocks s))=units s.
Proof.
 rewrite source_rows_intact. unfold physical.
 pose proof (every_unit_covered (units s)). destruct (split (units s)). exact H.
Qed.


Record Syntax := tree {
 sourceRows:list Line;
 fragments:list Part;
 votes:list (Unit*bool)
}.
Definition finish ls :=
 let nodes:=codeGaps ls in
 let ps:=prepare (length nodes) (dictionary nodes) 0 nodes in
 tree ls ps (parseUnits (map partUnit ps)).
Definition recognize (s:string) := finish (sourceBlocks s).
(* A derivation receives one string. The header width, matched pairs,
   field boundaries, hidden rows and fault votes are outputs. *)
Inductive Derives (s:string) : Syntax->Prop :=
 | DocumentRule grouped :
   Groups [] (physicalRows beginScope (classifiedSource s)) grouped ->
   Derives s (finish (definitions (length grouped) (protectSpans false 0 grouped))).

Theorem derivation s : Derives s (recognize s).
Proof. unfold recognize,sourceBlocks. apply DocumentRule,group_complete. Qed.
Theorem unique_tree s t : Derives s t -> recognize s=t.
Proof.
 intro H. inversion H;subst. unfold recognize,sourceBlocks.
 now rewrite (group_sound _ _ _ H0).
Qed.
Theorem exact_program s :
 fragments (recognize s) = documentParts (classifiedSource s).
Proof. reflexivity. Qed.
Theorem canonical_syntax s : exists t,
 Derives s t /\
 (forall other, Derives s other->other=t) /\
 physicalText (map spelling (sourceRows t))=units s /\
 owners (votes t)=map partUnit (fragments t) /\
 published (votes t)=map (fun u=>(u,localVote u)) (barriers (map partUnit (fragments t))) /\
 (forall body, let refs:=dictionary (sourceRows t) in
   Lexes refs None body (tokens refs body) /\
   (forall result, Lexes refs None body result->result=tokens refs body) /\
   flat_map slice (tokens refs body)=body).
Proof.
 exists (recognize s). split;[apply derivation|].
 split;[intros;now symmetry;apply unique_tree|].
 split;[apply exact_document|].
 split;[apply all_units|].
 split;[apply all_barriers|].
 intros body refs. destruct (lexical_cover refs body) as [L R]. split;[exact L|].
 split;[intros result D;exact (lexical_unique _ _ _ _ D _ L)|exact R].
Qed.

(* A broken region emits one literal spelling. An empty code body
   owns a caret row but not a single extra source character. *)
Theorem damaged_literal p :
 visibleInk p true=[inkOf 0 [] (TextRun (originalText p))] /\
 unitRole p true=ErrorRow.
Proof. now split. Qed.
Theorem adjacent_delimiters a b p q tail :
 codeGaps (entry a (Fenced Opening) p::entry b (Fenced Closing) q::tail)=
 entry a (Fenced Opening) p::
 entry (physicalRow [] Code [] [] [] false false) (Fenced Code) []::
 codeGaps (entry b (Fenced Closing) q::tail).
Proof. reflexivity. Qed.

Print Assumptions first_applicable.
Print Assumptions group_sound.
Print Assumptions exact_document.
Print Assumptions canonical_syntax.
