(* Positive refinement of the script font helpers. A code unit is not
   a grapheme. Pairing never crosses a requested endpoint. Qt strings,
   property access, value copies and appends use their value semantics.
   The trace of a visitor does not interpret arbitrary callback effects. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor Native NativeEdit
  Selection Restriction Rank Balance Reload NativeEntries UnifiedEdit ScriptFaceProgram.
Set Implicit Arguments.

(* A local queue and the English override inherit independently. There
   is an important asymmetry: Some [] disables the English override,
   whereas an empty local primary queue uses the default queue. *)
Definition wantedFonts d s :=
  fonts (match localQueue s with Some (x::xs) => x::xs | _ => primaryNames d end)
        (match localEnglish s with Some e => e | None => englishName d end).
Definition wantedNames d (side:bool) :=
  match side,englishName d with
  | true,(x::xs) => [x::xs]
  | _,_ => primaryNames d
  end.
Definition hasLocal s :=
  match localQueue s,localEnglish s with None,None=>false | _,_=>true end.
Definition configurable f :=
  match hasLocal (authored f),familyProperty f,automaticFamily f with
  | false,Some _,Some true=>true
  | false,Some _,_=>false
  | _,_,_=>true
  end.
Definition usable s :=
  match imageFormat s,fixedPitch s,objectKind s with
  | false,false,NoObject | false,false,TableCellObject | false,false,TableObject=>true
  | _,_,_=>false
  end.
Definition wantedFace d f western :=
  if configurable f then
    let q:=wantedNames d western in
    charFormat (authored f) (match q with []=>None | _=>Some q end)
               (if hasLocal (authored f) then None else Some true)
  else f.
Definition targetFace d f western :=
  if usable (authored f) then wantedFace (wantedFonts d (authored f)) f western else f.

(* The previous physical display choice never feeds into the next
   resolution, even after a default change and a switch of script. *)

(* Interval policy for the primary queue, independent of the generated
   Clang table. Outside every interval the Western queue is selected.
   This is the application's policy, not a Unicode script database. *)
Local Set Warnings "-abstract-large-number".
Definition primaryIntervals : list (nat*nat) :=
  (4352,4607)::(11904,42191)::(43360,43391)::(44032,55295)::
  (63744,64255)::(65040,65055)::(65072,65135)::(65280,65519)::
  (110576,110959)::(127488,127743)::(131072,262143)::nil.
Fixpoint outsideAll cp (intervals:list (nat*nat)) :=
  match intervals with
  | []=>true
  | (lo,hi)::rest=>andb (negb (andb (Nat.leb lo cp) (Nat.leb cp hi))) (outsideAll cp rest)
  end.
Definition scriptOf cp := outsideAll cp primaryIntervals.

(* The one-to-two code unit expansion here is the reference observation,
   not the boundary algorithm. A trailing high surrogate is a singleton. *)
Fixpoint labels (xs:Text) : list bool :=
  match xs with
  | []=>[]
  | x::rest=>
    match rest with
    | []=>[scriptOf x]
    | y::tail=>
      if andb (high x) (low y) then
        let b:=scriptOf (65536 + (x-55296)*1024 + (y-56320)) in b::b::labels tail
      else scriptOf x::labels rest
    end
  end.
Local Opaque scriptOf westernPoint high low.

Fixpoint copies {A:Type} (n:nat) (x:A) : list A :=
  match n with 0=>[] | S k=>x::copies k x end.

(* Every event must be nonempty and contiguous, must agree at every
   position with the independent labels, and must end at a script change
   or the end of the slice. The relation does not mention the scanner. *)
Definition boundaryAfter (b:bool) (tail:list bool) : Prop :=
  match tail with []=>True | h::_=>h<>b end.
Inductive Covers : nat -> list bool -> list Visit -> Prop :=
| noVisits i : Covers i [] []
| nextVisit i n b tail rest :
    boundaryAfter b tail -> Covers (i+S n) tail rest ->
    Covers i (copies (S n) b++tail) (visit i (i+S n) b::rest).
Inductive Held (start:nat) : nat -> Pending -> list bool -> Prop :=
| idle : Held start start None []
| openRun n b : Held start (start+S n) (Some (start,b)) (copies (S n) b).
Definition scanLaw xs :=
  forall start p active prefix, Held start p active prefix ->
  Covers start (prefix++labels xs) (scanRuns xs p active).

Definition runLaw text start stop trace :=
  match start,stop with
  | Offset a,Offset z=>
      if andb (Nat.ltb a z) (Nat.leb z (length text)) then
        let classes:=labels (selected text a (z-a)) in
        Covers a classes trace /\ a+length classes=z
      else trace=[]
  | _,_=>trace=[]
  end.

Definition visitCall (a:Args F_Formatting_scriptRuns) :=
  let '(t,(lo,(hi,(visitor,_)))):=a in (visitor,scriptRuns (units (spelling t)) lo hi).

(* Observation of a batch of format changes, independent of how runs are
   formed. Each input label owns exactly one destination position. The
   only positions that may be skipped are those already at their target.
   None means that there is no former format (new text). *)
Inductive Renders (old:option CharFormat) : nat -> list CharFormat -> list FormatChange -> Prop :=
| finished i : Renders old i [] []
| skipSame i f tail rest :
    old=Some f -> Renders old (S i) tail rest ->
    Renders old i (f::tail) rest
| emitDifferent i k f tail rest :
    old<>Some f -> Renders old (i+S k) tail rest ->
    Renders old i (copies (S k) f++tail) (changeFace i (i+S k) f::rest).

Definition deliverFace (old:option CharFormat) a z f :=
  match old with
  | None=>[changeFace a z f]
  | Some original=>appendIfChanged original a z f
  end.

Definition callback old base d f v :=
  deliverFace old (base+beginAt v) (base+stopAt v) (applyFace (forFormat d f) f (west v)).

(* Full-document input is compared to one desired format per original
   code unit. The separate zero-width notification is observable. *)
Definition activeScript f := andb (usable (authored f)) (configurable f).

Definition inputLaw intMax text f d events :=
  if Nat.ltb (length text) intMax then
    match text with
    | []=>events=[changeFace 0 0 f]
    | _=>Renders None 0 (map (targetFace d f) (labels text)) events
    end
  else events=[].

(* Fragment.length() and fragment.text().size() are distinct observations.
   A short text value causes the script scanner to reject the slice.
   The direct-format branch never asks Qt for fragment text. *)
Definition expectedCells d f xs b a z :=
  if activeScript f then
    if Nat.leb (z-b) (length xs)
    then map (targetFace d f) (labels (selected xs (a-b) (z-a))) else []
  else copies (z-a) f.
Definition appendLaw d frag from_ to_ f changes :=
  match validFragment frag,fragmentBase frag,from_,to_,fragmentLength frag with
  | true,Offset b,Offset a,Offset z,Offset n=>
    if andb (andb (Nat.leb b a) (Nat.ltb a z)) (Nat.leb (z-b) n) then
      Renders (Some (fragmentFormat frag)) a
        (expectedCells d f (units (fragmentText frag)) b a z) changes
    else changes=[]
  | _,_,_,_,_=>changes=[]
  end.

(* For a new input no positions may be skipped. Project the concrete
   text.mid arguments sent to QTextCursor::insertText, not a hypothetical
   reconstructed string. Keep the format attached to every code unit. *)
Definition payload (calls:list (Text*CharFormat)) := flat_map (@fst Text CharFormat) calls.
Definition attributesSent (calls:list (Text*CharFormat)) :=
  flat_map (fun item=>copies (length (fst item)) (snd item)) calls.
Lemma concatenate_slices text i n k :
  selected text i n ++ selected text (i+n) k=selected text i (n+k).
Proof.
  assert (E:forall i text,skipn (i+n) text=skipn n (skipn i (text:Text))).
  { intro j. induction j;intros [|x xs];try reflexivity;try apply IHj;now destruct n. }
  unfold selected. rewrite E. symmetry. apply concat_firstn.
Qed.

(* All preferences and QFont observations are free inputs. An existing
   nonempty list of blank names does not retry the legacy single-name key. *)
Definition retainNames (q:Queue) :=
  flat_map (fun x:Text=>match x with []=>[] | _=>[x] end) q.
Definition preferredQueue p :=
  let saved:=match savedQueue p with
    | []=>if legacyPresent p then [legacyName p] else []
    | names=>names
    end in
  match retainNames saved with
  | []=>match fallbackQueue p with []=>[fallbackName p] | names=>names end
  | names=>names
  end.

Fixpoint member (q:Queue) name : Prop :=
  match q with []=>False | x::xs=>name=x \/ member xs name end.

(* Position arithmetic. In particular, the absolute base+i and base+j
   passed to append do not exceed the original signed endpoint. *)
Fixpoint inside (lo hi:nat) (old:CharFormat) (s:StyleSource) (changes:list FormatChange) : Prop :=
  match changes with
  | []=>True
  | c::rest=>lo<=atFrom c /\ atFrom c<atTo c /\ atTo c<=hi /\
      newFace c<>old /\ authored (newFace c)=s /\ inside (atTo c) hi old s rest
  end.
Fixpoint allAuthored s (cells:list CharFormat) : Prop :=
  match cells with
  | []=>True
  | c::rest=>authored c=s /\ allAuthored s rest
  end.

(* Decode the argument trace without using a QTextCursor. Require a
   fresh point, a kept anchor and the format in that order. Paragraph
   updates form a separate suffix. A malformed call order does not
   silently count as a successful delivery. *)
Fixpoint readMoves (effects:list CursorOp) : list RawChange*list CursorOp :=
  match effects with
  | SetPoint a::KeepTo z::SetChars f::tail=>
      let '(xs,result):=readMoves tail in (rawChange a z f::xs,result)
  | _=>([],effects)
  end.
Fixpoint readMarks (effects:list CursorOp) : option (list ParagraphMark) :=
  match effects with
  | [EndBlock]=>Some []
  | SetPoint p::SetBlock f::tail=>
      match readMarks tail with Some rest=>Some ((p,f)::rest) | None=>None end
  | _=>None
  end.
Definition decodeBatch effects :=
  match effects with
  | []=>Some ([],[])
  | BeginBlock::body=>
    let '(changes,rest):=readMoves body in
    match readMarks rest with
    | Some markers=>Some (changes,markers)
    | None=>None
    end
  | _=>None
  end.

Definition asRaw change :=
  rawChange (Offset (atFrom change)) (Offset (atTo change)) (newFace change).

(* Entry points and arguments come from the generated native signatures.
   Object reads are partial external observations. None outside a call
   means its reference could not be interpreted, never a successful no-op.
   In a cursor observation Some None is a real cursor with no document.
   No observer supplies a target format or a segmentation. *)
Record Observations := observations {
  scriptValue:forall tag,Object tag->option ScriptFonts;
  formatValue:forall tag,Object tag->option CharFormat;
  fragmentValue:forall tag,Object tag->option Fragment;
  changeList:forall tag,Object tag->option (list RawChange);
  markerList:forall tag,Object tag->option (list ParagraphMark);
  cursorFonts:forall tag,Object tag->option (option FontEnvironment)
}.
Arguments scriptValue _ {tag} _.
Arguments formatValue _ {tag} _.
Arguments fragmentValue _ {tag} _.
Arguments changeList _ {tag} _.
Arguments markerList _ {tag} _.
Arguments cursorFonts _ {tag} _.
Section Calls.
Variable qt:Observations.

Definition familyCall (a:Args F_ScriptFonts_families) :=
  let '(self,(side,_)):=a in
  match scriptValue qt self with Some d=>Some (families d side) | None=>None end.
Definition inheritCall (a:Args F_ScriptFonts_forFormat) :=
  let '(self,(style,_)):=a in
  match scriptValue qt self,formatValue qt style with
  | Some d,Some f=>Some (forFormat d f)
  | _,_=>None
  end.
Definition applyCall (a:Args F_ScriptFonts_apply) :=
  let '(self,(style,(side,_))) :=a in
  match scriptValue qt self,formatValue qt style with
  | Some d,Some f=>Some (applyFace d f side)
  | _,_=>None
  end.

Definition appendCall (a:Args F_Formatting_appendTextFormats) :=
  let '(runs,(fonts_,(frag,(lo,(hi,(style,_)))))):=a in
  match changeList qt runs,scriptValue qt fonts_,fragmentValue qt frag,formatValue qt style with
  | Some prior,Some d,Some src,Some f=>Some (prior++map asRaw (formatChanges d src lo hi f))
  | _,_,_,_=>None
  end.

Definition resolveCall limit (a:Args F_Formatting_resolveInput) :=
  let '(text,(style,(fonts_,(emit,_)))):=a in
  match formatValue qt style,scriptValue qt fonts_ with
  | Some f,Some d=>Some (emit,resolveInput limit (units (spelling text)) f d)
  | _,_=>None
  end.

Definition insertCall limit (a:Args F_Formatting_insertProse) :=
  let '(cur,(text,(style,_))):=a in
  match cursorFonts qt cur,formatValue qt style with
  | Some (Some prefs),Some f=>Some (insertProse limit true (units (spelling text)) f prefs)
  | Some None,_=>Some []
  | _,_=>None
  end.

Definition batchCall (a:Args F_Markdown_applyFormats) :=
  let '(cur,(chars,(marks,_))):=a in
  match changeList qt chars,markerList qt marks with
  | Some changes,Some markers=>Some (cur,applyFormats changes markers)
  | _,_=>None
  end.

End Calls.

(* The suffix representation of the loop must justify both the original
   at(at) and its guarded lookahead. Prove the correspondence with indexed
   reads at every nonempty suffix, including the classification repeated
   after an inner break. No seam assumption is made on either endpoint. *)
Definition safeReads text a z :=
  z<=length text /\ forall prefix x tail,
    selected text a (z-a)=prefix++x::tail ->
    let p:=a+length prefix in
    a<=p /\ p<z /\ get text p=x /\ p+1<=z /\
    match tail with
    | []=>p+1=z
    | y::_=>p+1<z /\ get text (p+1)=y /\ p+2<=z
    end.
