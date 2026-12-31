(* The decoder is given only the emitted UTF-16 document. It derives
   the delimiter kind, language and all code rows, including empty rows,
   and requires the closing marker to exhaust this standalone block. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor FenceProgram
 FenceLexer FenceWriter ContainerProgram RawSource FencedCommand.
Set Implicit Arguments.

Record BlockData := data { wave:bool; language:Text; body:Text }.
Definition header (s:Text) :=
 match s with
 | []=>None
 | c::_=>if orb (Nat.eqb c 96) (Nat.eqb c 126)
    then Some (Nat.eqb c 126,unquote (snd (markerTail c s))) else None
 end.
Fixpoint codeRows (rs:list Row) :=
 match rs with
 | []=>None
 | r::rest=>
   match role r with
   | Closing=>match rest with []=>Some [] | _=>None end
   | Code=>match codeRows rest with
       | Some more=>Some (original r::more) | None=>None end
   | _=>None end end.
Definition decodeRows (rs:list Row) :=
 match rs with
 | []=>None
 | r::rest=>
   match role r,header (original r),codeRows rest with
   | Opening,Some (kind,lang),Some (x::xs)=>Some (data kind lang (flatten (rows x xs)))
   | _,_,_=>None end end.
Definition readBlock wire := decodeRows (referenceRows beginScope (physical wire)).

Lemma recover_language mode n lang :
 header (delimiter mode n++FenceProgram.token lang)=Some (mode,lang).
Proof.
 pose proof (any_language lang) as [D S].
 pose proof (@run_end mode (FenceProgram.token lang) (3+n) S) as R.
 unfold delimiter. destruct mode.
 - change (Some (true,unquote (snd (markerTail (symbol true)
    (copies (3+n) (symbol true)++FenceProgram.token lang))))=Some (true,lang)).
   rewrite R. cbn [snd]. now rewrite D.
 - change (Some (false,unquote (snd (markerTail (symbol false)
    (copies (3+n) (symbol false)++FenceProgram.token lang))))=Some (false,lang)).
   rewrite R. cbn [snd]. now rewrite D.
Qed.
Lemma recover_rows lines edge :
 codeRows (map (fun t=>row t Code) lines++[row edge Closing])=Some lines.
Proof.
 induction lines as [|x xs IH];[reflexivity|].
 cbn [map app codeRows role original]. now rewrite IH.
Qed.
Theorem full_block mode text lang :
 readBlock (FenceWriter.encode text lang mode)=Some (data mode lang text).
Proof.
 unfold readBlock. rewrite literal_reopens.
 unfold intendedRows,intendedOpening,intendedEdge.
 cbn [decodeRows original role].
 rewrite recover_language,recover_rows. unfold physical.
 pose proof (every_unit_covered text) as H. destruct (split text) as [x xs].
 cbn [headRow tailRows]. now rewrite H.
Qed.
Theorem block_unique a b x y m n :
 FenceWriter.encode a x m=FenceWriter.encode b y n -> a=b /\ x=y /\ m=n.
Proof.
 intro E. pose proof (full_block m a x) as D. rewrite E,full_block in D.
 now injection D as M X A;subst.
Qed.
Theorem reopen_after_edit limit old lang commands mode cuts :
 let submitted:=blockString (editPayload limit old commands) lang mode in
 let disk:=readString (pieces cuts (units submitted)) in
 decodeRows (fromString disk)=Some
   (data mode (units lang) (units (expectPayload limit old commands))).
Proof.
 intros submitted disk. unfold fromString,disk,submitted,readString.
 rewrite read_pieces,exact_string,block_units,payload_exact.
 apply full_block.
Qed.
Print Assumptions full_block.
Print Assumptions block_unique.
Print Assumptions reopen_after_edit.
