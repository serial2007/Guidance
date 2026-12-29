(* A historical positional record is a sequence of source slices. A
   JSON decoder may validate the grammar, but never spells these slices. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor NativeEdit Rendering Native
  Restriction Reload IndexedRows.
Set Implicit Arguments.

Require Import Metadata.
Fixpoint scanFields state (body:Text) : Rows :=
  match body with
  | [] => rows [] []
  | x::rest =>
    let after:=scanFields (next state x) rest in
    if comma state x then rows [] (headRow after::tailRows after)
    else rows (x::headRow after) (tailRows after)
  end.
Definition joinFields r :=
  headRow r ++ flat_map (fun v=>44::v) (tailRows r).
Lemma at_comma state x : comma state x=true -> x=44.
Proof.
  destruct state as [[| |] [|d]];try discriminate. apply eqb_true.
Qed.
Theorem exact_lexemes body : forall state, joinFields (scanFields state body)=body.
Proof.
  induction body as [|x rest IH];intro state;[reflexivity|].
  cbn [scanFields]. specialize (IH (next state x)).
  destruct (scanFields (next state x) rest) as [h t].
  destruct (comma state x) eqn:C.
  - apply at_comma in C. subst x. now rewrite <-IH.
  - now rewrite <-IH.
Qed.

(* No top-level separator inside this item, and it leaves the scanner
   ready for the next item. All internal strings, nesting and whitespace
   are allowed. The whole-array round trip above needs no such premise. *)
Fixpoint field (s:Scanner) xs :=
  match xs with
  | [] => s=top
  | x::rest => comma s x=false /\ field (next s x) rest
  end.
Lemma one_item v : forall s, field s v -> scanFields s v=rows v [].
Proof.
  induction v as [|x v IH];intro s;[reflexivity|].
  intros [C T]. cbn [scanFields]. now rewrite C,(IH _ T).
Qed.
Lemma field_and_rest v rest : forall s, field s v ->
  scanFields s (v++44::rest)=
    rows v (headRow (scanFields top rest)::tailRows (scanFields top rest)).
Proof.
  induction v as [|x v IH];intros s H.
  - change (s=top) in H. now subst s.
  - destruct H as [C T]. cbn [app scanFields]. now rewrite C,(IH _ T).
Qed.
Fixpoint wellDelimited items :=
  match items with []=>True | x::xs=>field top x /\ wellDelimited xs end.
Theorem all_items h rest :
  wellDelimited (h::rest) -> scanFields top (joinFields (rows h rest))=rows h rest.
Proof.
  revert h. induction rest as [|x rest IH];intros h [F T].
  - unfold joinFields. cbn [headRow tailRows flat_map].
    assert (E:h++[]=h) by (clear;induction h;cbn [app];auto;now f_equal).
    rewrite E. now apply one_item.
  - unfold joinFields. cbn [headRow tailRows flat_map app].
    rewrite field_and_rest;[|exact F].
    specialize (IH _ T). unfold joinFields in IH. cbn [headRow tailRows] in IH.
    now rewrite IH.
Qed.
Print Assumptions exact_lexemes.
Print Assumptions all_items.

Definition absent : Text := 110::117::108::108::[].
Fixpoint lookup (all:list Text) i :=
  match all,i with [] ,_=>absent | h::_,0=>h | _::rest,S n=>lookup rest n end.
Definition copy (all:list Text) (link:option nat) :=
  match link with None=>absent | Some i=>lookup all i end.
Lemma kept_token xs v tail : copy (xs++v::tail) (Some (length xs))=v.
Proof. unfold copy. induction xs;[reflexivity|exact IHxs]. Qed.
Theorem relocated_token prefix suffix earlier v later :
  map (copy (earlier++v::later)) (prefix++Some (length earlier)::suffix)=
   map (copy (earlier++v::later)) prefix ++
   v :: map (copy (earlier++v::later)) suffix.
Proof.
  induction prefix as [|x xs IH];cbn [map app];[now rewrite kept_token|now rewrite IH].
Qed.
Theorem no_positional_transfer all links :
  map (copy all) (None::links)=absent::map (copy all) links.
Proof. reflexivity. Qed.
Definition encode xs :=
  match xs with []=>[] | h::rest=>joinFields (rows h rest) end.
Fixpoint identity (items:list Text) i :=
  match items with []=>[] | _::rest=>Some i::identity rest (S i) end.
Lemma next_index (prefix:list Text) x :
  length (prefix++[x])=S (length prefix).
Proof. rewrite length_app. cbn [length]. now rewrite <-plus_n_Sm,<-plus_n_O. Qed.
Lemma all_same rest : forall prefix,
  map (copy (prefix++rest)) (identity rest (length prefix))=rest.
Proof.
  induction rest as [|x rest IH];intro prefix;[reflexivity|].
  cbn [identity map]. rewrite kept_token. specialize (IH (prefix++[x])).
  rewrite next_index,<-app_assoc in IH. f_equal;exact IH.
Qed.
Theorem identity_spelling body :
  let parts:=scanFields top body in
  let items:=headRow parts::tailRows parts in
  encode (map (copy items) (identity items 0))=body.
Proof.
  cbn zeta. pose proof (all_same (headRow (scanFields top body)::tailRows (scanFields top body)) []) as H.
  cbn [length app] in H. rewrite H. unfold encode. apply exact_lexemes.
Qed.
Theorem only_annotation left original right revised :
  splice (left++original++right) (length left) (length original) revised=
    left++revised++right /\
  splice (left++revised++right) (length left) (length revised) original=
    left++original++right.
Proof. split;apply write_exact. Qed.
Print Assumptions identity_spelling.
Print Assumptions relocated_token.
Print Assumptions only_annotation.
