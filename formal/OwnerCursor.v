(* Parsed input groups are in source order. Width is the number of
   emitted body units, not the physical source length. A group can be a
   held repair, an object, any joined rows, or a zero-output boundary.
   The only ordinal consumed here is the ordinal of a nonempty body row,
   as in BodyOwners::bindLines. Cf. references.py:visibility and owner. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering StringEditor NativeEdit Rank Balance.
Set Implicit Arguments.

Record Observed := group {
  source:Text; draft:bool; declaration:bool;
  emittedGlyph:bool; hasMarkup:bool; readerUnits:nat
}.
Definition produces g :=
  orb (draft g)
    (andb (negb (declaration g))
      (orb (emittedGlyph g) (andb (hasMarkup g) (Nat.ltb 0 (readerUnits g))))).
Definition wire g := source g++[LF].
Definition bytes := flat_map wire.
Fixpoint rank xs :=
  match xs with
  | []=>0
  | g::rest=>if produces g then S (rank rest) else rank rest
  end.
Fixpoint locate offset xs i :=
  match xs with
  | []=>None
  | g::rest=>
    let next:=offset+length (wire g) in
    if produces g then match i with
      | 0=>Some (offset,length (source g))
      | S j=>locate next rest j end
    else locate next rest i
  end.

(* This is a property of every occurrence, not a unique string search.
   Earlier groups may repeat the exact source and rendered label. *)
Lemma address prefix : forall g suffix start,
  produces g=true ->
  locate start (prefix++g::suffix) (rank prefix) =
    Some (start+length (bytes prefix),length (source g)).
Proof.
  induction prefix as [|x xs IH];intros g tail start G.
  - cbn [app rank locate]. rewrite G. unfold bytes. cbn. now rewrite <-plus_n_O.
  - cbn [app rank locate]. change (bytes (x::xs)) with (wire x++bytes xs).
    rewrite length_app,assoc. destruct (produces x);now apply IH.
Qed.
Theorem held_source prefix suffix text hidden ink markup units :
  let g:=group text true hidden ink markup units in
  locate 0 (prefix++g::suffix) (rank prefix)=Some (length (bytes prefix),length text).
Proof. intro g. exact (address prefix g suffix 0 eq_refl). Qed.
Theorem silent_boundary text rest i pos :
  let g:=group text false false false true 0 in
  locate pos (g::rest) i=locate (pos+length (wire g)) rest i.
Proof. reflexivity. Qed.

(* The former physical-row zip is wrong for any invisible predecessor
   and nonempty duplicate-free or repeated editable target. *)
Theorem physical_rank_is_not_body_rank invisible target suffix :
  let a:=group invisible false false false true 0 in
  let b:=group target true false false false 0 in
  locate 0 (a::b::suffix) 0<>Some (0,length invisible).
Proof.
  intros a b. change (Some (length (invisible++[LF]),length target)<>Some (0,length invisible)).
  rewrite length_app. destruct (length invisible);discriminate.
Qed.

(* A scalar editing position inside this E row determines a source
   splice. There is no caller-supplied source start or chosen match. *)
Theorem exact_repair prefix suffix left old right value hidden ink markup units cuts :
  let row:=left++old++right in
  let active:=group row true hidden ink markup units in
  let doc:=bytes prefix++row++LF::bytes suffix in
  match locate 0 (prefix++active::suffix) (rank prefix) with
  | None=>False
  | Some (p,_)=>
    let at_:=p+length left in
    let next:=splice doc at_ (length old) value in
    next=bytes prefix++(left++value++right)++LF::bytes suffix /\
    splice next at_ (length value) old=doc /\
    readFile (pieces cuts next)=next
  end.
Proof.
  intros row active doc.
  unfold active. rewrite held_source. cbn zeta. unfold doc,row.
  rewrite read_pieces,<-length_app,<-!app_assoc,!(app_assoc (bytes prefix) left).
  rewrite !write_exact. repeat split.
Qed.
Print Assumptions address.
Print Assumptions physical_rank_is_not_body_rank.
Print Assumptions exact_repair.
