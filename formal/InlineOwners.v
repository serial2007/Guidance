(* No precomputed lexical classification is needed for an inline code
   paragraph. Even markup-looking first units cannot start a block. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Damage ScopeBoundaries SourceLex ContainerProgram FenceProgram FenceLexer
 RetainedRows CodeSpanProgram CodePayload CodeSpan EmphasisProgram OwnerSequence.
Require InlineScope.

Lemma no_lf s : noBreak s=false -> RetainedRows.plain s=true.
Proof.
 unfold noBreak. induction s as [|x xs IH];[reflexivity|].
 cbn [any RetainedRows.plain]. unfold LF. destruct (Nat.eqb 10 x) eqn:E;[discriminate|].
 destruct (Nat.eqb x 10) eqn:F;[apply eqb_true in F;subst;discriminate|auto].
Qed.
Lemma combine s t :
 RetainedRows.plain s=true -> RetainedRows.plain t=true -> RetainedRows.plain (s++t)=true.
Proof.
 induction s;[auto|]. cbn [RetainedRows.plain app]. destruct (Nat.eqb a LF);[discriminate|auto].
Qed.
Lemma inline_plain protect s:
 RetainedRows.plain (writeCode protect s)=true.
Proof.
 destruct (body_exact protect s) as [_ [_ [P _]]]. apply no_lf in P.
 unfold writeCode. set (v:=payload _ _). fold v in P.
 assert (F:RetainedRows.plain (fence v)=true).
 { unfold fence. now destruct (any _ _). }
 apply combine;[exact F|]. apply combine;[|exact F].
 unfold insideCode. destruct (padding v);[|exact P].
 cbn [RetainedRows.plain]. apply combine;[exact P|reflexivity].
Qed.
Lemma marks_plain m s : RetainedRows.plain s=true -> RetainedRows.plain (wrap m s)=true.
Proof.
 intro P. unfold wrap. assert (D:RetainedRows.plain (deletion m)=true) by (destruct m as [[] [] []];reflexivity).
 assert (S:RetainedRows.plain (stars m)=true) by (destruct m as [[] [] []];reflexivity).
 repeat apply combine;assumption.
Qed.

Lemma tick_tail s :rowText (s++[96])=s++[96].
Proof.
 induction s;[reflexivity|]. cbn [app rowText]. rewrite IHs. destruct s;reflexivity.
Qed.
Lemma tick_short x t :Nat.eqb x 96=false ->
 readFence (96::x::t++[96])=None /\
 readFence (96::96::x::t++96::[96])=None.
Proof.
 intro X. unfold readFence.
 change (nativeRow (rowText ((96::[x])++t++[96]))=None /\
         nativeRow (rowText ((96::96::[x])++t++[96]++[96]))=None).
 rewrite !app_assoc,!tick_tail. cbn [app]. split.
 - destruct t;unfold nativeRow;cbn [indent app Nat.eqb];unfold classifyRun;cbn [countRun];now rewrite X.
 - unfold nativeRow;cbn [indent app Nat.eqb];unfold classifyRun;cbn [countRun];now rewrite X.
Qed.
Lemma two_tick s protect:
 exists t,writeCode protect s=96::t /\ readFence (96::t)=None.
Proof.
 destruct (body_exact protect s) as [N _].
 destruct (CodeSpan.padded_edges N) as [A [B _]].
 unfold writeCode. cbv zeta. unfold fence.
 destruct (insideCode _) as [|x t];[contradiction|].
 change (Nat.eqb 96 x=false) in B. rewrite <-CodeSpan.mirror_tick in B.
 destruct (tick_short x t B) as [L R].
 destruct (any _ _);eexists;split;[reflexivity|exact R|reflexivity|exact L].
Qed.
Lemma not_an_opener m s protect:
 let x:=wrap m (writeCode protect s) in
 x<>[] /\ kind (scan beginScope x)=Prose /\ next (scan beginScope x)=beginScope.
Proof.
 destruct (two_tick s protect) as [t [H T]]. rewrite H.
 destruct m as [[] [] []];cbv zeta;cbn [wrap stars deletion copies app bold italic strike Nat.add];rewrite ?append_nil;split;try discriminate.
 all: try solve [destruct t as [|x [|y t]];split;reflexivity].
 all: change (scan beginScope (96::t)) with (match readFence (96::t) with Some m=>view Open (pos (96::t) 0 0) (context [] (Some m) 0) | None=>view Prose (pos (96::t) 0 0) beginScope end).
 all: rewrite T;split;reflexivity.
Qed.
Theorem inline_closed m protect s :closed (Inline m protect s).
Proof.
 destruct (not_an_opener m s protect) as [A [B C]].
 split;[exact A|]. split;[apply marks_plain,inline_plain|auto].
Qed.

(* The input type carries no widths, line classifications, observed
   parse result or expected spelling. Styled rows have an explicit
   boundary condition. Both code cases accept every QString. *)
Require ClipboardDelivery FencedCommand HtmlSequence SourceMarkup AnchorStream.
Inductive Entry :=
 | Span (m:Marks) (protect:bool) (s:string)
 | Block (wave:bool) (body language:string)
 | Rich (f:HtmlSequence.Fragment)
        (top:regular (HtmlSequence.wire f))
        (characters:FencedCommand.encodable (HtmlSequence.wire f))
 | Protected (es:list AnchorStream.Element)
        (top:regular (AnchorStream.assemble es))
        (characters:FencedCommand.encodable (AnchorStream.assemble es)).
Definition part e:=match e with
 | Span m p s=>Inline m p (units s)
 | Block w b l=>Program w (units b) (units l)
 | Rich f _ _=>Styled f
 | Protected es _ _=>Mixed es end.
Definition wire es:=encode (map part es).
Definition content es:=map logical (map part es).

Lemma entry_closed e:closed (part e).
Proof. destruct e;[apply inline_closed|exact I|assumption|assumption]. Qed.
Lemma all_closed es:supported (map part es).
Proof. induction es;[exact I|exact (conj (entry_closed _) IHes)]. Qed.
Lemma entry_units e:FencedCommand.encodable (fragment (part e)).
Proof.
 destruct e as [m p s|w b l|f C E|es C E];[|apply FencedCommand.block_units|exact E|exact E].
 cbn [part fragment]. unfold wrap.
 assert (A:FencedCommand.encodable (stars m)) by (destruct m as [[] [] []];reflexivity).
 assert (B:FencedCommand.encodable (deletion m)) by (destruct m as [[] [] []];reflexivity).
 apply FencedCommand.joined_bytes;[exact B|]. apply FencedCommand.joined_bytes;[exact A|].
 apply FencedCommand.joined_bytes;[apply ClipboardDelivery.code_bytes|]. now apply FencedCommand.joined_bytes.
Qed.
Theorem wire_units es:FencedCommand.encodable (wire es).
Proof.
 unfold wire. induction es as [|e t IH];[reflexivity|]. cbn [map encode].
 apply FencedCommand.joined_bytes;[apply entry_units|]. destruct t;[reflexivity|].
 apply FencedCommand.joined_bytes;[unfold join;destruct (part e),(part e0);reflexivity|exact IH].
Qed.
Theorem any_sequence refs es:decode refs (wire es)=Done (content es).
Proof. apply round_trip,all_closed. Qed.
Print Assumptions inline_closed.
Print Assumptions any_sequence.
