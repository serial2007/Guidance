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

Theorem math_before_escape c next :
 openMath c next=true -> leading c next (openMath c next)=MathStart.
Proof.
 intro M. rewrite M. unfold openMath in M.
 destruct (Nat.eqb c 36) eqn:D.
 - apply eqb_true in D. subst;reflexivity.
 - destruct (Nat.eqb c 92) eqn:B;[|discriminate].
   apply eqb_true in B. subst;reflexivity.
Qed.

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

(* Physical ownership is conserved by every intermediate pass. In
   particular, reference definitions, setext and table rules are not
   rendered as text but their exact source is retained. *)

(* The grammar has no implicit characters. Only projection adds an
   editable row to an adjacent opening and closing delimiter. *)
Definition classifiedSource (s:string) := decideRows horizontal beginScope (physical (units s)).
Definition sourceBlocks (s:string) :=
 let ls:=SourceBlocks.blocks [] (physicalRows beginScope (classifiedSource s)) in
 definitions (length ls) (protectSpans false 0 ls).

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

(* A broken region emits one literal spelling. An empty code body
   owns a caret row but not a single extra source character. *)
