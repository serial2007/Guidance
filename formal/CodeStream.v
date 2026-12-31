(* The lexical decision is made on the complete string. Invisible
   separators never create a content item, even when the payload itself
   contains the spelling of that separator. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rank Balance StringEditor SourceLex
 SourceMarkup SourceLayers SourceDisplay RecoveryPath ObjectBinding
 CodeSpanProgram CodePayload CodeSpan ImageTarget ObjectStream.
Set Implicit Arguments.

Definition separator:Text:=60::33::45::45::45::45::62::[].
Definition comment:=OpaqueHtml (60::33::45::45::[]) separator.
Lemma silent refs prior rest :
 nextToken refs prior (separator++rest)=take (length separator) comment.
Proof. reflexivity. Qed.
Lemma invisible i active :
 content (inkOf i active comment)=[].
Proof. unfold content. now destruct (any _ _). Qed.

Definition stitch a b :=
 if joins a b then a++separator++b else a++b.
Lemma head_append a b : a<>[] -> begins (a++b)=begins a.
Proof. destruct a;[contradiction|reflexivity]. Qed.
Lemma tail_append a b : b<>[] -> ends (a++b)=ends b.
Proof.
 intro B. unfold ends. rewrite back_join. apply head_append.
 intro E. pose proof (back_twice b) as H. rewrite E in H. apply B. now symmetry.
Qed.
Lemma join_edges a b : joins a b=andb (ends a) (begins b).
Proof. reflexivity. Qed.
Lemma stitch_nil a : stitch a []=a.
Proof. unfold stitch. rewrite join_edges. destruct (ends a);apply ScopeBoundaries.append_nil. Qed.
Lemma stitch_assoc a b c : stitch (stitch a b) c=stitch a (stitch b c).
Proof.
 destruct b as [|h t].
 - rewrite stitch_nil. reflexivity.
 - assert (H:h::t<>[]) by discriminate.
   assert (L:begins (stitch (h::t) c)=begins (h::t)).
   { unfold stitch. destruct (joins _ _);now apply head_append. }
   assert (R:ends (stitch a (h::t))=ends (h::t)).
   { unfold stitch. destruct (joins _ _);[rewrite tail_append|];try apply tail_append;
     try assumption;discriminate. }
   unfold stitch at 1 3. rewrite !join_edges,L,R.
   unfold stitch. rewrite !join_edges.
   destruct (ends a),(begins (h::t)),(ends (h::t)),(begins c);
     cbn [andb];repeat rewrite <-app_assoc;reflexivity.
Qed.

Inductive Part := Embedded (item:Item) | Snippet (protect:bool) (code:Text).
Definition encode p :=
 match p with Embedded i=>emit i | Snippet more s=>writeCode more s end.
Inductive Data := ObjectValue (k:ObjectKey) | CodeValue (s:Text) | Unexpected.
Definition logical p :=
 match p with Embedded i=>ObjectValue (wanted i) | Snippet _ s=>CodeValue s end.
Definition readPart t :=
 match identityOf t with
 | Some k=>[ObjectValue k]
 | None=>match instruction t with
   | CodeRun s=>[CodeValue s] | OpaqueHtml _ _=>[] | _=>[Unexpected] end
 end.
Fixpoint rightWire parts :=
 match parts with []=>[] | p::xs=>stitch (encode p) (rightWire xs) end.
Fixpoint writeFrom out parts :=
 match parts with []=>out | p::xs=>writeFrom (stitch out (encode p)) xs end.
Lemma left_writer parts : forall out, writeFrom out parts=stitch out (rightWire parts).
Proof.
 induction parts;intro out;[symmetry;apply stitch_nil|].
 cbn [writeFrom rightWire]. now rewrite IHparts,stitch_assoc.
Qed.
Lemma code_end more s : ends (writeCode more s)=true.
Proof.
 unfold writeCode. rewrite app_assoc,tail_append;unfold fence;
 destruct (any _ _);try discriminate;reflexivity.
Qed.
Lemma read_one refs prior p tail :
 let rest:=if joins (encode p) tail then separator++tail else tail in
 encode p<>[] /\ exists action,
 nextToken refs prior (encode p++rest)=take (length (encode p)) action /\
 readPart (tokenAt (encode p) action)=[logical p].
Proof.
 intro rest. destruct p as [i|more s].
 - destruct (exact_item i) as [N [action [K E]]].
   split;[exact N|]. exists action. split;[apply E|].
   unfold readPart. cbn [encode]. now rewrite K.
 - split.
   + cbn [encode]. unfold writeCode,fence. now destruct (any _ _).
   + exists (CodeRun s). split;[|reflexivity].
     apply code_round_trip. unfold rest. rewrite join_edges. cbn [encode].
     rewrite code_end. destruct (begins tail) eqn:B;[reflexivity|exact B].
Qed.

Lemma take_one refs prior n body tail action :
 body<>[] -> nextToken refs prior (body++tail)=take (length body) action ->
 lex (S n) refs prior (body++tail)=tokenAt body action::
   lex n refs (Some (MathProgram.peek (reverseText body))) tail.
Proof.
 intros N E. set (input:=body++tail).
 assert (L:lex (S n) refs prior input=
   let a:=nextToken refs prior input in let k:=tokenWidth input a in
   let raw:=firstn k input in
   tokenAt raw (op a)::lex n refs (Some (MathProgram.peek (reverseText raw))) (skipn k input)).
 { unfold input. destruct body;[contradiction|reflexivity]. }
 rewrite L. unfold input. rewrite E. unfold tokenWidth. cbn [width op].
 now rewrite consume,keep_prefix,drop_prefix by assumption.
Qed.
Lemma remaining (a b:Text) n : a<>[] -> length (a++b)<=S n -> length b<=n.
Proof.
 destruct a as [|x xs];[contradiction|]. intros _ H.
 apply le_S_n in H. change (length (xs++b)<=n) in H. rewrite length_app,comm in H.
 eapply trans;[apply plus_left|exact H].
Qed.

Theorem parse_sequence refs parts : forall n prior, length (rightWire parts)<=n ->
 flat_map readPart (lex n refs prior (rightWire parts))=map logical parts.
Proof.
 induction parts as [|p ps IH];intros n prior H;[now destruct n|].
 pose proof (read_one refs prior p (rightWire ps)) as Q.
 destruct Q as [N [action [E K]]].
 cbn [rightWire] in H |- *. unfold stitch in H |- *.
 destruct (joins (encode p) (rightWire ps)) eqn:J.
 -
   destruct n as [|n];[destruct (encode p);[contradiction|inversion H]|].
   rewrite (@take_one _ _ n _ _ _ N E). cbn [flat_map]. rewrite K.
   pose proof (@remaining _ _ _ N H) as R.
   destruct n as [|n];[inversion R|].
   rewrite (@take_one _ _ n separator (rightWire ps) comment ltac:(discriminate) (silent _ _ _)).
   cbn [flat_map]. rewrite IH;[reflexivity|].
   exact (@remaining separator _ n ltac:(discriminate) R).
 -
   destruct n as [|n];[destruct (encode p);[contradiction|inversion H]|].
   rewrite (@take_one _ _ n _ _ _ N E). cbn [flat_map]. rewrite K,IH;[reflexivity|].
   exact (@remaining _ _ _ N H).
Qed.
Definition decodeSequence refs raw := flat_map readPart (tokens refs raw).
Theorem complete_stream refs parts :
 decodeSequence refs (writeFrom [] parts)=map logical parts.
Proof.
 rewrite left_writer. change (decodeSequence refs (rightWire parts)=map logical parts).
 apply parse_sequence,le_n.
Qed.
Theorem unique_order parts other :
 writeFrom [] parts=writeFrom [] other -> map logical parts=map logical other.
Proof.
 intro H. rewrite <- (complete_stream [] parts),H. apply complete_stream.
Qed.
Print Assumptions complete_stream.
Print Assumptions unique_order.
