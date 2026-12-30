(* The literal overlay is applied after the ordinary fragment restore.
   Keep the escaped bit separate from authored text and format keys. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations NativeEdit Rendering Selection StringEditor
 Rank Balance RefHistory FragmentState FragmentProgram.
Set Implicit Arguments.
Definition Unit := (Cell*bool)%type.
Definition flag (x:Unit) := (fst x,true).
Definition paint (s:list Unit) a z :=
 firstn a s++map flag (firstn (z-a) (skipn a s))++skipn z s.
Fixpoint overlays intervals s :=
 match intervals with
 | []=>s
 | (a,z)::rest=>overlays rest (paint s a z)
 end.
Definition restoreLiteral present a z w (s:list Unit) :=
 overlays (marks present a z w (S (length s))) s.
Lemma flag_length xs : length (map flag xs)=length xs.
Proof. induction xs;cbn;congruence. Qed.
Lemma paint_selected pre selection post :
 paint (pre++selection++post) (length pre) (length pre+length selection)=
 pre++map flag selection++post.
Proof.
 unfold paint. rewrite read_prefix,read_after,sub_plus,read_prefix.
 rewrite <-length_app,(app_assoc pre selection),read_after. reflexivity.
Qed.
Lemma fits_tail n extra : Nat.ltb n (S (n+extra))=true.
Proof. cbn [Nat.ltb Nat.leb]. apply le_plus. Qed.
Lemma nonempty_span n k : k<>0 -> Nat.ltb n (n+k)=true.
Proof.
 intro H. destruct k;[contradiction|]. rewrite <-plus_n_Sm. cbn [Nat.ltb Nat.leb]. apply le_plus.
Qed.

Theorem no_literal a z w xs : restoreLiteral false a z w xs=xs.
Proof. reflexivity. Qed.
Theorem no_invalid_selection present a z w xs :
 (z<=a \/ length xs<z) -> restoreLiteral present a z w xs=xs.
Proof.
 unfold restoreLiteral,marks. intros [H|H].
 - assert (K:Nat.ltb a z=false) by (apply Restriction.less_false,le_bool,H).
   rewrite K. now destruct present.
 - assert (K:Nat.ltb z (S (length xs))=false) by (apply Restriction.less_false,le_bool,H).
   rewrite K. now destruct (andb present _).
Qed.

Theorem single_mark pre (selection post:list Unit) :
 length selection<>0 ->
 restoreLiteral true (length pre) (length pre+length selection) 0 (pre++selection++post)=
 pre++map flag selection++post.
Proof.
 intro N. unfold restoreLiteral,marks. rewrite !length_app,assoc,nonempty_span, fits_tail by assumption.
 apply paint_selected.
Qed.

Theorem paired_marks (pre opener payload closer post:list Unit) :
 length opener=length closer -> length opener<>0 ->
 let a:=length pre in
 let z:=length pre+length opener+length payload+length closer in
 restoreLiteral true a z (length opener) (pre++opener++payload++closer++post)=
 pre++map flag opener++payload++map flag closer++post.
Proof.
 intros E N a z.
 assert (K:Nat.ltb a z=true).
 { unfold a,z. rewrite <-!assoc. apply nonempty_span.
   destruct (length opener);[contradiction|discriminate]. }
 assert (W:Nat.eqb (length opener) 0=false) by (destruct opener;[contradiction|reflexivity]).
 assert (C:z-length opener=length pre+length opener+length payload).
 { unfold z. rewrite <-E. rewrite comm,sub_plus. reflexivity. }
 assert (L:length (pre++opener++payload++closer++post)=z+length post)
   by (unfold z;now rewrite !length_app,!assoc).
 unfold restoreLiteral,marks. rewrite L,K,fits_tail,W,C.
 cbn [andb overlays]. unfold a. rewrite paint_selected.
 set (head:=pre++map flag opener++payload).
 assert (P:length head=length pre+length opener+length payload)
   by (unfold head;now rewrite !length_app,flag_length,assoc).
 pose proof (paint_selected head closer post) as R.
 rewrite P in R. unfold head in R. rewrite <-!app_assoc in R. exact R.
Qed.
Print Assumptions no_invalid_selection.
Print Assumptions single_mark.
Print Assumptions paired_marks.
