(* One domain for native entry points. In particular an ordinary C++
   method and a callback registered by it are distinct invocations. An
   unlowered entry has no semantics here. Never interpret it as a no-op. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering Schedule Kernel StringEditor
  Native NativeEdit DirectUpdate Damage Functions DelimiterProgram NativeEntries
  DraftProgram MarkupProgram CommandProgram Commands.
Set Implicit Arguments.

Record Object (tag:NativeType) : Set := object {
  address:Argument; lifetime:Argument; fields:Text
}.
Record Cursor : Set := cursor {
  cursorDocument:Argument; cursorRevision:Argument;
  cursorAnchor:Argument; cursorPoint:Argument; cursorComplex:bool
}.
Definition interpretation (ty:Kind) : Set :=
  match ty with
  | Integer=>Argument | Extent=>nat | Boolean=>bool
  | Textual=>option string | Unit16=>CodeUnit | CursorValue=>Cursor
  | DelimiterStage=>Stage | DelimiterKey=>Key | DelimiterAction=>Action
  | External k=>Object k
  end.
Fixpoint product (types:list Kind) : Set :=
  match types with
  | []=>Datatypes.unit
  | ty::rest=>(interpretation ty * product rest)%type
  end.
Definition Args (entry:Entry) := product (signature entry).
Record Invocation : Set := call { entry:Entry; arguments:Args entry }.

(* Every call carries exactly one value for each parameter, including
   the receiver when present. There is no minimum payload size, cursor
   order, validity assumption, or mandatory non-null string. *)
Inductive Values : list Kind -> Set :=
| empty : Values []
| more : forall kind rest, interpretation kind -> Values rest -> Values (kind::rest).
Fixpoint unpack types : product types -> Values types :=
  match types return product types -> Values types with
  | []=>fun _=>empty
  | k::rest=>fun args=>@more k rest (fst args) (unpack rest (snd args))
  end.
Fixpoint pack types (vs:Values types) : product types :=
  match vs in Values ts return product ts with
  | empty=>tt
  | @more k rest v tail=>(v,pack tail)
  end.
Lemma pack_exact types (args:product types) : pack (unpack types args)=args.
Proof.
  induction types as [|ty rest IH];[destruct args;reflexivity|].
  destruct args as [v a]. cbn [unpack pack fst snd]. now rewrite IH.
Qed.
Theorem every_argument c :
  @call (entry c) (pack (unpack (signature (entry c)) (arguments c)))=c.
Proof. destruct c;cbn [entry arguments]. rewrite pack_exact. reflexivity. Qed.
Print Assumptions every_argument.

Definition spelling (s:option string) :=
  match s with Some value=>value | None=>EmptyString end.
Definition submitSlice limit d (a:Args F_Editor_publishSlice) :=
  let '(_, (start, (stop, (text, _)))):=a in
  publishSlice limit (units (source d)) start stop (units (spelling text)).
Theorem slice_from_call limit d (a:Args F_Editor_publishSlice) :
  let '(_, (start, (stop, (text, _)))):=a in
  submitSlice limit d a=Commands.expected limit (units (source d)) start stop (units (spelling text)).
Proof.
  destruct a as [self [start [stop [text [rich []]]]]].
  apply arbitrary_slice.
Qed.
Print Assumptions slice_from_call.

Definition dispatchMarker (a:Args F_DelimiterKernel_decide) :=
  let '(pending,(typedKey,(block,(edge,(protectedText,(escaped,(available,_))))))) := a in
  decide pending typedKey block edge protectedText escaped available.
Definition dispatchExit (a:Args F_DelimiterKernel_authorize) :=
  let '(proposal,(block,(matched,_))) := a in authorize proposal block matched.
Definition dispatchDraft (a:Args F_DraftKernel_authorized) :=
  let '(live,(bound,(exclusive,(writable,(active,_))))) := a in
  authorized live bound exclusive writable active.
Definition dispatchPoint (a:Args F_MarkupKernel_emptyOwner) :=
  let '(eligible,(basis,(old,(start,(removed,_))))) := a in
  emptyOwner eligible basis old start removed.

(* One executable path after lowering. The same command is fed to the
   independent full scan and the incremental renderer, including when
   the instruction is an invalid selection, undo, redo, or composition. *)
Definition applyRequest broken cfg limit m (e:Request) :=
  advance broken cfg limit m e.
Theorem request_frame broken cfg limit m e pos narrow width extras :
  invariant broken cfg m ->
  let next:=applyRequest broken cfg limit m e in
  let old:=F broken cfg (logic m) in
  let referenceFrame:=F broken cfg (send limit (logic m) e) in
  logic next=send limit (logic m) e /\ invariant broken cfg next /\
  applyOne old (R broken cfg limit m e narrow width extras) pos (reference old pos)=
    reference referenceFrame pos /\
  (reference old pos<>reference referenceFrame pos ->
    written (request narrow width old (projection next)) extras pos=true).
Proof.
  intros I next old ref.
  destruct (@direct_edit broken cfg limit m e pos narrow width extras I) as [A [B C]].
  split;[exact A|]. split;[exact B|]. split;[exact C|].
  intro diff. unfold next,applyRequest. rewrite (projected_correct B),A.
  unfold written,request. destruct (localDamage _ _ _);[|reflexivity].
  destruct (coversPixel (changes _ _) pos) eqn:W;[reflexivity|].
  exfalso. exact (diff (row_coverage _ _ _ W)).
Qed.
Print Assumptions request_frame.
