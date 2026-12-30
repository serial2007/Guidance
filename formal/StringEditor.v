(* Public state and payloads are strings. A presentation, document tree,
   list of spans or association table is never the source. *)
From Corelib Require Import Init.Byte Lists.ListDef.
Require Import EditRender Operations Rendering Schedule Kernel Native.
Set Implicit Arguments.

(* One character position is exactly one QChar, including an unpaired
   surrogate. Strings contain no implicit terminal paragraph character.
   File encoding is a separate interface, never a cursor coordinate. *)
Record CodeUnit := word16 { lowByte : byte; highByte : byte }.
Inductive string : Set :=
| EmptyString
| String (character:CodeUnit) (remaining:string).
Fixpoint ofWords (xs:list CodeUnit) :=
  match xs with [] => EmptyString | x::rest => String x (ofWords rest) end.
Fixpoint words (s:string) :=
  match s with EmptyString => [] | String x rest => x::words rest end.
Fixpoint bytes (s:string) :=
  match s with
  | EmptyString => []
  | String x rest => lowByte x::highByte x::bytes rest
  end.
Definition bit (b:bool) : nat := if b then 1 else 0.
Definition digits (x:bool) n := bit x+n+n.
Definition packByte (ch:byte) n :=
  let '(a,(b,(c,(d,(e,(f,(g,h))))))) := to_bits ch in
  digits a (digits b (digits c (digits d (digits e (digits f (digits g (digits h n))))))).
Definition unit (ch:CodeUnit) := packByte (lowByte ch) (packByte (highByte ch) 0).
Definition unpack {A:Type} n (pair:nat -> A) := (Nat.odd n,pair (Nat.div2 n)).
Definition octet n :=
  of_bits (unpack n (fun b => unpack b (fun c => unpack c (fun d =>
           unpack d (fun e => unpack e (fun f => unpack f (fun g => unpack g Nat.odd))))))).
Definition dropByte n :=
  Nat.div2 (Nat.div2 (Nat.div2 (Nat.div2 (Nat.div2 (Nat.div2 (Nat.div2 (Nat.div2 n))))))).
Lemma digit_low b n : Nat.odd (digits b n)=b.
Proof.
  induction n as [|n IH].
  - destruct b; reflexivity.
  - unfold digits in *. rewrite <- plus_n_Sm.
    destruct b; simpl in *; exact IH.
Qed.
Lemma digit_high b n : Nat.div2 (digits b n)=n.
Proof.
  induction n as [|n IH].
  - destruct b; reflexivity.
  - unfold digits in *. rewrite <- plus_n_Sm.
    destruct b; simpl in *; now rewrite IH.
Qed.
Lemma read_byte c n : octet (packByte c n)=c /\ dropByte (packByte c n)=n.
Proof.
  unfold octet, dropByte, packByte, unpack.
  pose proof (of_bits_to_bits c) as H.
  destruct (to_bits c) as [a [b [d [e [f [g [h i]]]]]]].
  repeat rewrite digit_high. repeat rewrite digit_low. split; [exact H|reflexivity].
Qed.
Definition decodeUnit n := word16 (octet n) (octet (dropByte n)).
Lemma roundtrip_unit c : decodeUnit (unit c)=c.
Proof.
  destruct c as [lo hi]. unfold decodeUnit,unit. cbn [lowByte highByte].
  destruct (read_byte lo (packByte hi 0)) as [L D].
  rewrite D,L,(proj1 (read_byte hi 0)). reflexivity.
Qed.
Definition units s := map unit (words s).
Definition asString (xs:Text) := ofWords (map decodeUnit xs).
Theorem exact_string s : asString (units s) = s.
Proof.
  unfold asString,units. induction s as [|ch s IH]; [reflexivity|].
  cbn [words map ofWords]. now rewrite roundtrip_unit, IH.
Qed.

(* Positions are untrusted. Both endpoints may be negative, in reverse
   order, past the end, or too large to represent in the widget. The caller
   supplies no grant, replacement width, valid range or cached parse. *)
Inductive Argument := Negative (magnitude:nat) | Offset (value:nat).
Record Selection := range { anchor : Argument; focus : Argument }.
(* Insertion attributes are carried as their full code-unit sequence.
   Do not identify inherited attributes with an equal explicit value. *)
Record Attention := attention {
  origin : nat; caret : nat; attributes : Text
}.
Definition initialAttention := attention 0 0 [].
Record Endpoint := snapshot { textOf : string; attentionOf : Attention }.
Inductive Request :=
| Write (selection : Selection) (payload:string)
| Select (selection:Selection) | SetAttributes (values:Text)
| CommitText (value:string) | PasteHere
| CopyRange (selection : Selection)
| CutRange (selection : Selection)
| PasteRange (selection : Selection)
| ComposeText (payload:string)
| InputMethodCommit (relative removed:Argument) (payload draft:string)
| DropComposition | StepBack | StepForward
| ReplaceSource (payload:string) | OpenSource (payload:string)
| LeaveRow | Store | Redraw.
Record Document := document {
  currentEnd : Endpoint; undoStack : list Endpoint; redoStack : list Endpoint;
  clip : string; composition : option string
}.
Definition source d := textOf (currentEnd d).
Definition attentionAt d := attentionOf (currentEnd d).
Definition focused d := range (Offset (origin (attentionAt d))) (Offset (caret (attentionAt d))).
Definition pointAt d a :=
  document (snapshot (source d) a) (undoStack d) (redoStack d) (clip d) (composition d).
Definition replace (d:Document) (s:string) pos :=
  let next := attention pos pos (attributes (attentionAt d)) in
  document (snapshot s next) (currentEnd d :: undoStack d) [] (clip d) None.
Definition size s := length (units s).
Definition spliceString s a n v := asString (splice (units s) a n (units v)).
Definition selectString s a n := asString (selected (units s) a n).

Definition bounds (s:string) (selection:Selection) : option (nat*nat) :=
  match anchor selection, focus selection with
  | Offset x, Offset y =>
      let a:=lowerEdge x y in let z:=upperEdge x y in
      if Nat.leb z (size s) then Some (a,z-a) else None
  | _,_ => None
  end.
(* A logical document may contain any code units. An edit cannot tear
   an existing scalar or CRLF. Both the native builder and selection
   contract check the two boundaries, independently of Markdown syntax. *)
Definition endpoints s a n := andb (seam (units s) a) (seam (units s) (a+n)).
Definition writable limit s a n v :=
  andb (spliceable (size s) a n (size v) limit) (endpoints s a n).
Definition change limit d selection v :=
  match bounds (source d) selection with
  | None => d
  | Some (a,n) =>
      if writable limit (source d) a n v
      then replace d (spliceString (source d) a n v) (a+size v) else d
  end.
Definition pick limit d selection (cut:bool) :=
  match bounds (source d) selection with
  | None | Some (_,0) => d
  | Some (a,S k) =>
      let n:=S k in
      if andb cut (negb (writable limit (source d) a n EmptyString)) then d else
      let changed := if cut then replace d (spliceString (source d) a n EmptyString) (a+size EmptyString) else d in
      document (currentEnd changed) (undoStack changed) (redoStack changed)
               (selectString (source d) a n) (composition changed)
  end.
(* Deletion requires a write or cut. The absence of a clipboard payload
   never authorizes removing a selection or creating a history step. *)
Definition paste limit d selection :=
  match clip d with EmptyString=>d | value=>change limit d selection value end.
(* Resolve an IME replacement in the string with its selection removed.
   The two cuts can be disjoint in either order. Preedit belongs to the
   live state, never to the stored string or an undo endpoint. *)
Definition placeDraft d draft :=
  document (currentEnd d) (undoStack d) (redoStack d) (clip d)
    (match draft with EmptyString=>None | _=>Some draft end).
Definition relativePosition a delta :=
  match delta with
  | Offset k=>Some (a+k)
  | Negative k=>if Nat.ltb a k then None else Some (a-k)
  end.
Definition originalCut a n p := if Nat.ltb a p then p+n else p.
Definition safeCuts s a n p k :=
  andb (endpoints s a n)
    (andb (seam (units s) (originalCut a n p)) (seam (units s) (originalCut a n (p+k)))).
Definition imeCaret a p k added :=
  if Nat.ltb a p then a else if Nat.leb a (p+k) then p+added else a-k+added.
Definition relativeInput limit d delta removed v draft :=
  let s:=source d in
  if Nat.leb (size s) limit then
    match bounds s (focused d),removed with
    | Some (a,n),Offset k=>
      match relativePosition a delta with
      | None=>d
      | Some p=>
        let rest:=size s-n in
        if andb (andb (Nat.leb (p+k) rest)
                      (Nat.leb (rest-k+size v+size draft) limit)) (safeCuts s a n p k)
        then
          match v,k with
          | EmptyString,0=>placeDraft d draft
          | _,_=>let remaining:=firstn a (units s)++skipn (a+n) (units s) in
            let next:=firstn p remaining++units v++skipn (p+k) remaining in
            placeDraft (replace d (asString next) (imeCaret a p k (size v))) draft
          end
        else d
      end
    | _,_=>d
    end
  else d.
Definition send limit d req :=
  match req with
  | Write sel value => change limit d sel value
  | CommitText value => change limit d (focused d) value
  | PasteHere => paste limit d (focused d)
  | Select sel =>
    match anchor sel,focus sel with
    | Offset a,Offset b =>
      if andb (Nat.leb a (size (source d))) (Nat.leb b (size (source d)))
      then pointAt d (attention a b (attributes (attentionAt d))) else d
    | _,_ => d
    end
  | SetAttributes values =>
      pointAt d (attention (origin (attentionAt d)) (caret (attentionAt d)) values)
  | CopyRange sel => pick limit d sel false
  | CutRange sel => pick limit d sel true
  | PasteRange sel => paste limit d sel
  | ComposeText payload => document (currentEnd d) (undoStack d) (redoStack d) (clip d) (Some payload)
  | InputMethodCommit delta removed value draft=>relativeInput limit d delta removed value draft
  | DropComposition | LeaveRow => document (currentEnd d) (undoStack d) (redoStack d) (clip d) None
  | StepBack =>
      match undoStack d with
      | [] => d
      | p::ps => document p ps (currentEnd d::redoStack d) (clip d) None
      end
  | StepForward =>
      match redoStack d with
      | [] => d
      | p::ps => document p (currentEnd d::undoStack d) ps (clip d) None
      end
  | ReplaceSource value => replace d value 0
  | OpenSource value => document (snapshot value initialAttention) [] [] (clip d) None
  | Store | Redraw => d
  end.
Lemma sub_le a b c :
  Nat.leb a b=true -> Nat.leb (a-c) (b-c)=true.
Proof.
  revert a b. induction c; intros [|a] [|b]; simpl; try discriminate; auto.
Qed.
Theorem bounds_authorized s sel a n :
  bounds s sel = Some (a,n) -> permits 0 (size s) a n = true.
Proof.
  destruct sel as [[x|x] [y|y]]; cbn [bounds anchor focus]; try discriminate.
  unfold lowerEdge, upperEdge. destruct (Nat.leb x y) eqn:E.
  - destruct (Nat.leb y (size s)) eqn:L; try discriminate.
    intro B. inversion B; subst a n. unfold permits. rewrite (leb_chain _ _ _ E L).
    exact (sub_le _ _ x L).
  - apply swap_order in E. destruct (Nat.leb x (size s)) eqn:L; try discriminate.
    intro B. inversion B; subst a n. unfold permits. rewrite (leb_chain _ _ _ E L).
    exact (sub_le _ _ y L).
Qed.

(* Every supplied value has defined behavior. There is no validity premise
   for the request. A rejected call is a stuttering step on the whole state. *)
Definition accepted limit d sel v :=
  match bounds (source d) sel with
  | None => false
  | Some (a,n) => writable limit (source d) a n v
  end.
Theorem invalid_preserves_everything limit d sel v :
  accepted limit d sel v = false -> change limit d sel v = d.
Proof.
  unfold accepted,change. destruct (bounds _ _) as [[a n]|]; [|auto].
  intros H. now rewrite H.
Qed.
Theorem next_call_unaffected limit d sel v req :
  accepted limit d sel v=false ->
  send limit (change limit d sel v) req = send limit d req.
Proof. intro H. now rewrite (invalid_preserves_everything _ _ _ _ H). Qed.
Theorem input_total limit d sel v :
  change limit d sel v = d \/
  exists a n, bounds (source d) sel = Some (a,n) /\
    permits 0 (size (source d)) a n = true /\
    source (change limit d sel v) =
      asString (firstn a (units (source d)) ++ units v ++ skipn (a+n) (units (source d))) /\
    source (send limit (change limit d sel v) StepBack) = source d /\
    send limit (send limit (change limit d sel v) StepBack) StepForward = change limit d sel v.
Proof.
  unfold change. destruct (bounds _ _) as [[a n]|] eqn:B; [|now left].
  destruct (writable _ _ _ _ _); [|now left].
  right. exists a,n. split; [reflexivity|]. split.
  - now apply (@bounds_authorized _ _ _ _ B).
  - repeat split.
Qed.
Theorem paste_is_input limit d sel :
  clip d<>EmptyString ->
  send limit d (PasteRange sel) = send limit d (Write sel (clip d)).
Proof. cbn [send]. unfold paste. destruct (clip d);[contradiction|reflexivity]. Qed.
Theorem empty_paste limit d sel : clip d=EmptyString ->
  send limit d PasteHere=d /\ send limit d (PasteRange sel)=d.
Proof. cbn [send]. unfold paste. intro E. now rewrite E. Qed.
Theorem empty_selection limit d sel a : bounds (source d) sel=Some (a,0) ->
  send limit d (CopyRange sel)=d /\ send limit d (CutRange sel)=d.
Proof. cbn [send]. unfold pick. intro E. now rewrite E. Qed.

Definition storeString damage cuts s :=
  saveFile boundary damage cuts (units s).
Definition readString file := asString (readFile file).
Theorem no_string_changes damage cuts s :
  readString (storeString damage cuts s) = s.
Proof. unfold storeString, readString. rewrite file_exact. apply exact_string. Qed.

Definition inputUnits d := units (source d).
Definition frameFor damage c s := openFrame boundary damage c (units s).
Definition stable damage c limit d actions :=
  let keys := frameKeys boundary damage in
  visible (cache (settle (live keys paintRow keyEq c
    (send limit) inputUnits composition (start keys paintRow c inputUnits d) actions))).
Theorem all_string_calls damage c cuts limit d actions :
  let final := source (run (send limit) d actions) in
  readString (storeString damage cuts final) = final /\
  stable damage c limit d actions = frameFor damage c (readString (storeString damage cuts final)).
Proof.
  cbn zeta. rewrite no_string_changes. split; [reflexivity|].
  unfold stable. rewrite stable_state. reflexivity.
Qed.
Print Assumptions input_total.
Print Assumptions next_call_unaffected.
Print Assumptions no_string_changes.
Print Assumptions all_string_calls.

Lemma comm a b : a+b=b+a.
Proof.
  induction a; simpl; [apply plus_n_O|].
  now rewrite IHa, <- plus_n_Sm.
Qed.
Lemma assoc a b c : a+(b+c)=(a+b)+c.
Proof. induction a; simpl; [reflexivity| now rewrite IHa]. Qed.
Lemma choose_edges a b (rev:bool) :
  Nat.leb a b=true ->
  (if rev then lowerEdge b a else lowerEdge a b)=a /\
  (if rev then upperEdge b a else upperEdge a b)=b.
Proof.
  intro H. unfold lowerEdge, upperEdge. rewrite H. destruct rev; simpl; [|auto].
  destruct (Nat.leb b a) eqn:E; [|auto].
  assert (a=b).
  { revert b E H. induction a; intros [|b]; simpl; intros; try discriminate; auto. }
  subst. auto.
Qed.
Definition choose (rev:bool) a b :=
  if rev then range (Offset b) (Offset a) else range (Offset a) (Offset b).
Lemma edges a b (rev:bool) :
  Nat.leb a b=true ->
  lowerEdge (if rev then b else a) (if rev then a else b) = a /\
  upperEdge (if rev then b else a) (if rev then a else b) = b.
Proof. intros H. specialize (choose_edges a b rev H). now destruct rev. Qed.
Lemma legal_bounds l x r s (rev:bool) :
  units s=l++x++r ->
  bounds s (choose rev (length l) (length l+length x)) = Some (length l,length x).
Proof.
  intro H. unfold bounds,size. rewrite H, !length_app, assoc.
  destruct (edges (length l) (length l+length x) rev (le_plus _ _)) as [A B].
  destruct rev; cbn [choose anchor focus] in *;
    rewrite A,B,le_plus,sub_plus; reflexivity.
Qed.
Lemma suffix_fits n a b :
  Nat.leb (a+b) n=true -> Nat.leb b (n-a)=true.
Proof.
  revert n. induction a; intros [|n]; simpl; try discriminate; auto.
Qed.
Lemma size_legal a n r added limit :
  Nat.leb (a+n+r) limit=true -> Nat.leb (a+r+added) limit=true ->
  spliceable (a+n+r) a n added limit=true.
Proof.
  intros H P. unfold spliceable.
  assert (O : Nat.leb a (a+n+r)=true) by (rewrite <- assoc; apply le_plus).
  assert (Z : Nat.leb n (a+n+r)=true) by (rewrite (comm a n),<-assoc;apply le_plus).
  assert (K : a+n+r-n=a+r) by (rewrite (comm a n),<-assoc;apply sub_plus).
  rewrite H,O,Z,K,<-assoc,sub_plus,le_plus.
  rewrite (leb_chain _ _ _ (le_plus _ _) P), (suffix_fits _ _ _ P). reflexivity.
Qed.
Theorem legal_edit_commits d l x r v rev limit :
  units (source d) = l ++ x ++ r ->
  endpoints (source d) (length l) (length x)=true ->
  Nat.leb (length l+length x+length r) limit=true ->
  Nat.leb (length l+length r+size v) limit=true ->
  change limit d (choose rev (length l) (length l + length x)) v =
    replace d (asString (l ++ units v ++ r)) (length l + size v).
Proof.
  intros original edgesOK oldFits newFits.
  unfold change. rewrite (legal_bounds l x r _ rev original).
  unfold writable. rewrite edgesOK. unfold size at 1. rewrite original, !length_app, assoc, (size_legal _ _ _ _ _ oldFits newFits).
  unfold spliceString. now rewrite original,write_exact.
Qed.
Print Assumptions legal_edit_commits.

(* A keystroke, commit, paste or computed replacement has no privileged
   payload. At a collapsed selection every string is an insertion. The
   theorem quantifies over the delimiter text too. *)
Theorem every_insert d l r v rev limit :
  units (source d) = l ++ r ->
  endpoints (source d) (length l) 0=true ->
  Nat.leb (length l + 0 + length r) limit=true ->
  Nat.leb (length l + length r + size v) limit=true ->
  change limit d (choose rev (length l) (length l + 0)) v =
     replace d (asString (l ++ units v ++ r)) (length l + size v).
Proof. intros. now apply (legal_edit_commits d l [] r v rev limit). Qed.

(* Crossing a structural edge after a delimiter command produces two
   disjoint effects. The pending input is consumed inside the payload
   while the following paragraph is emitted after the closing marker. *)
Theorem leave_payload beforeText transientText closer suffix :
  let p := Change beforeText transientText [] (Change closer [] suffix (Tail [])) in
  execute p (before p) = beforeText ++ closer ++ suffix.
Proof.
  assert (emptyTail : forall x:Text, x ++ [] = x).
  { intro x. induction x; simpl; [reflexivity|now rewrite IHx]. }
  cbn zeta. rewrite batch_preserves_unowned. cbn [after app]. now rewrite emptyTail.
Qed.
Print Assumptions every_insert.
Print Assumptions leave_payload.
