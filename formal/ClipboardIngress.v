(* The reference claims precede the Qt import. Each is indexed by the
   field in the incoming markup. The reader can return arbitrary slots,
   including a different cell, repeated labels or no slots at all. *)
From Corelib Require Import Lists.ListDef Setoids.Setoid.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance
 Selection Restriction Damage ScopeBoundaries PasteProgram ClipboardTransferProgram.
Require OwnerPath OwnerReplay CodeStream CodeSpan CodePayload CodeSpanProgram
 SourceMarkup SourceLex FencedCommand FenceWriter ContainerProgram RawSource
 SourceRows FenceLexer Clipboard WebFormulaProgram InlineScope BlockCodec CodeCell Bridge.

Lemma same_field x y:address x y=true <-> x=y.
Proof.
 destruct x as [a b c],y as [d e f].
 unfold address. cbn [grid row column]. rewrite !andb_iff.
 split.
 - intros [[A B] C]. apply eqb_true in A,B,C. now subst.
 - intro E. injection E as -> -> ->. now rewrite !self_equal.
Qed.

Definition represents (c d:Claim):Prop :=
 owner c=owner d /\ fenced c=fenced d /\ data c=data d /\
 (fenced c=true -> language c<>[] -> language c=language d).
Theorem agreement c d:agrees c d=true <-> represents c d.
Proof.
 unfold agrees,compatibleCode,represents.
 rewrite !andb_iff,same_field,!OwnerReplay.equal_iff.
 destruct (fenced c),(fenced d);cbn [orb negb];try solve [intuition discriminate].
 destruct (language c) as [|a l];cbn [length Nat.eqb orb negb].
 - intuition congruence.
 - rewrite OwnerReplay.equal_iff. intuition congruence.
Qed.

Inductive Same : list Claim->list Claim->Prop :=
 | same_nil : Same [] []
 | same_next c d cs ds:represents c d ->Same cs ds -> Same (c::cs) (d::ds).
Theorem alternate_exact claims actual :
 alternative claims actual=true <-> Same claims actual.
Proof.
 revert actual. induction claims as [|c cs IH];intros [|d ds];
 try solve [split;[discriminate|intro H;inversion H]].
 - split;constructor.
 - cbn [alternative]. rewrite andb_iff,agreement,IH.
   split;[intros [P Q];now constructor|intro H;inversion H;auto].
Qed.
Theorem occurrence cs ds :
 alternative cs ds=true ->
 forall prefix c suffix,cs=prefix++c::suffix ->
 exists before d after,ds=before++d::after /\ length before=length prefix /\
   represents c d /\ Same prefix before /\ Same suffix after.
Proof.
 intro E. apply alternate_exact in E.
 intros prefix. revert cs ds E. induction prefix as [|h t IH];intros cs ds E c suffix H;
 subst cs;inversion E as [|x y l r P Q];subst.
 - exists [],y,r. split;[reflexivity|]. split;[reflexivity|]. split;[assumption|]. now split;[constructor|].
 - destruct (IH _ _ Q c suffix eq_refl) as [b [d [a [R [N [D [B A]]]]]]].
   exists (y::b),d,a. split;[now rewrite R|]. split;[now cbn;rewrite N|].
   split;[exact D|]. split;[now constructor|exact A].
Qed.

Definition positioned (token:nat->Text) i c s :=
 tag s=token i /\ location s=owner c /\ (fenced c=true ->head s=true /\ tail s=true).
Lemma site_exact token i c s :
 fits token i c s=true <-> positioned token i c s.
Proof.
 unfold fits,fitsSlot,positioned. rewrite !andb_iff,OwnerReplay.equal_iff,same_field.
 destruct (fenced c);cbn [negb orb];[rewrite andb_iff|];intuition congruence.
Qed.
Definition sites (xs:list Region):=flat_map (fun r=>match r with Pending s=>[s]|_=>[] end) xs.
Definition codes (xs:list Region):=flat_map (fun r=>match r with Installed c=>[c]|_=>[] end) xs.
Definition untouched (xs:list Region):=flat_map (fun r=>match r with Outside x=>[x]|_=>[] end) xs.
Definition expected c:=claim (owner c) (fenced c) (data c) (if fenced c then language c else []).
Definition origins xs:=map expected xs.
Theorem restore token parts:forall i claims,
 codes parts=[] ->
 accept token i claims (sites parts)=true ->
 let result:=reverseInstall claims parts in
 codes result=origins claims /\ sites result=[] /\ untouched result=untouched parts.
Proof.
 induction parts as [|p parts IH];intros i claims H A.
 - destruct claims;[repeat split|discriminate].
 - destruct p as [txt|s|d].
   + cbn [sites flat_map app] in A. cbn [codes flat_map app] in H.
     destruct (IH i claims H A) as [C [P U]].
     cbn [reverseInstall codes sites untouched flat_map app].
     unfold codes,sites,untouched in *. now rewrite C,P,U.
   + destruct claims as [|c cs];[discriminate|].
     change (andb (fits token i c s) (accept token (S i) cs (sites parts))=true) in A.
     apply andb_iff in A as [F A]. apply site_exact in F as [_ [S0 _]].
     destruct (IH (S i) cs H A) as [C [P U]].
     change (installed c s::codes (reverseInstall cs parts)=expected c::origins cs /\
             sites (reverseInstall cs parts)=[] /\ untouched (reverseInstall cs parts)=untouched parts).
     unfold installed,expected. now rewrite S0,C,P,U.
   + discriminate.
Qed.

(* The external contract is on typed occurrences, not on displayed
   characters. This counter-condition catches simultaneous erasure from
   source and screen, even for a single cell and unchanged text. *)
Definition readCode (r:Region):=match r with
 | Installed c=>[(owner c,fenced c,data c)] | _=>[] end.
Definition meaning c:=(owner c,fenced c,data c).
Theorem role_preserved token i claims parts :
 codes parts=[] -> accept token i claims (sites parts)=true ->
 flat_map readCode (reverseInstall claims parts)=map meaning claims.
Proof.
 intros H A. pose proof (proj1 (restore token parts i claims H A)) as R.
 assert (E:forall l,flat_map readCode l=map meaning (codes l)).
 { induction l as [|[t|s|c] l IH];try reflexivity;cbn [readCode codes flat_map app map] in *;
    now rewrite IH. }
 rewrite E,R. unfold origins. clear. induction claims;[reflexivity|].
 cbn [map meaning expected]. now rewrite IHclaims.
Qed.
Theorem joint_loss token i claims parts before c rest :
 codes parts=[] -> accept token i claims (sites parts)=true ->
 reverseInstall claims parts=before++Installed c::rest ->
 flat_map readCode (before++Outside (data c)::rest)<>map meaning claims.
Proof.
 intros H A E. rewrite <-(role_preserved token i claims parts H A),E.
 intro K. apply (f_equal (@length _)) in K. rewrite !flat_join,!length_app in K.
 cbn [flat_map readCode app length] in K. rewrite <-plus_n_Sm in K.
 generalize K. generalize (length (flat_map readCode before)+length (flat_map readCode rest)).
 intro n. clear. induction n;[discriminate|intro E;injection E as D;exact (IHn D)].
Qed.

(* The payload below is the claim of that rank, not a body supplied by
   the spelling writer. Prose on the right can contain arbitrary markup.
   A touching tick is handled by the stream seam theorem below. *)
Theorem in_field token i claims parts prefix c suffix refs prior more rest :
 codes parts=[] -> accept token i claims (sites parts)=true ->
 claims=prefix++c::suffix -> fenced c=false -> CodePayload.begins rest=false ->
 exists actual,
 firstn 1 (skipn (length prefix) (codes (reverseInstall claims parts)))=[actual] /\
 owner actual=owner c /\ fenced actual=false /\
 let wire:=CodeSpanProgram.writeCode more (data actual) in
 SourceMarkup.nextToken refs prior (wire++rest)=
 SourceMarkup.take (length wire) (SourceMarkup.CodeRun (data c)).
Proof.
 intros H A E B D. rewrite (proj1 (restore token parts i claims H A)),E.
 exists (expected c). split.
 - unfold origins. rewrite InlineScope.map_concat.
   rewrite <-(@map_length _ _ expected prefix).
   generalize (map expected prefix). clear. induction l;[reflexivity|exact IHl].
 - split;[reflexivity|]. split;[exact B|]. now apply CodeSpan.code_round_trip.
Qed.
Theorem block_at token i claims parts prefix c suffix mode :
 codes parts=[] -> accept token i claims (sites parts)=true ->
 claims=prefix++c::suffix -> fenced c=true ->
 exists actual,firstn 1 (skipn (length prefix) (codes (reverseInstall claims parts)))=[actual] /\
 owner actual=owner c /\ fenced actual=true /\
 BlockCodec.readBlock (FenceWriter.encode (data actual) (language actual) mode)=
    Some (BlockCodec.data mode (language c) (data c)) /\
 CodeCell.readField (CodeCell.writeField (language actual) (data actual))=
    Some (language c,data c).
Proof.
 intros H A E B. rewrite (proj1 (restore token parts i claims H A)),E.
 exists (expected c). split.
 - unfold origins. rewrite InlineScope.map_concat.
   rewrite <-(@map_length _ _ expected prefix).
   generalize (map expected prefix). clear. induction l;[reflexivity|exact IHl].
 - unfold expected. rewrite B. split;[reflexivity|]. split;[reflexivity|].
   split;[apply BlockCodec.full_block|apply CodeCell.field_round_trip].
Qed.
Definition item (protect:bool) c:=CodeStream.Snippet protect (data c).
Theorem mixed_stream token i claims parts refs earlier later protect :
 codes parts=[] -> accept token i claims (sites parts)=true ->
 let live:=codes (reverseInstall claims parts) in
 CodeStream.decodeSequence refs
    (CodeStream.writeFrom [] (earlier++map (item protect) live++later))=
 map CodeStream.logical earlier++map (fun c=>CodeStream.CodeValue (data c)) claims++
 map CodeStream.logical later.
Proof.
 intros H A live. unfold live.
 rewrite CodeStream.complete_stream,(proj1 (restore token parts i claims H A)),!InlineScope.map_concat.
 assert (E:forall cs,map CodeStream.logical (map (item protect) (origins cs))=
                 map (fun c=>CodeStream.CodeValue (data c)) cs).
 { induction cs;[reflexivity|]. unfold origins in *. cbn [map]. now rewrite IHcs. }
 now rewrite E.
Qed.

(* Language recognition can affect only the text before a separately
   delimited child. Its contents participate in neither the test nor
   the construction of the label. *)
Definition titled one clean heading standalone labelled known same (pre body post:Text) :=
 if caption one clean heading standalone labelled known same
 then (if labelled then None else Some pre,body)
 else (None,pre++body++post).
Theorem title_keeps_child one clean heading standalone labelled known same pre body post :
 let result:=titled one clean heading standalone labelled known same pre body post in
 (snd result=pre++body++post \/ snd result=body) /\
 (fst result=Some pre ->
    one=true /\ clean=true /\ heading=true /\ standalone=true /\
    labelled=false /\ known=true /\ snd result=body) /\
 (heading=false \/ one=false \/ (labelled=true /\ same=false) ->
    result=(None,pre++body++post)).
Proof.
 unfold titled,caption.
 destruct one,clean,heading,standalone,labelled,known,same;
   cbn [andb fst snd];intuition discriminate.
Qed.
Theorem web_has_code md rich defaultMD plainEmpty emptyView other image formula looks carrier :
 md=true \/ rich=true ->
 Clipboard.webChoice md rich defaultMD plainEmpty false emptyView false other image formula looks carrier true=
 Clipboard.WebFragment.
Proof.
 intro H. unfold Clipboard.webChoice,externalMarkup.
 destruct md,rich,defaultMD,plainEmpty,emptyView,carrier;cbn;intuition discriminate.
Qed.
Print Assumptions title_keeps_child.
Print Assumptions block_at.
Print Assumptions in_field.
Print Assumptions joint_loss.

(* The fragment path closes a fence, but omits final separators. An
   ordinary trailing blank must be carried by the structural writer.
   A table exit is supplied by the table unless a suffix shares it. *)
Theorem terminal_owner suffix frame :
 deferTail true true suffix frame=false <-> suffix=false /\ frame=true.
Proof. destruct suffix,frame;cbn;intuition discriminate. Qed.
Theorem no_trailing_loss empty prose suffix frame :
 deferTail empty prose suffix frame=false ->
 empty=true ->prose=true ->frame=true /\ suffix=false.
Proof. intros H A B. subst empty prose. destruct (proj1 (terminal_owner _ _) H) as [F G]. now split. Qed.
Print Assumptions no_trailing_loss.
