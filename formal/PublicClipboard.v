(* Provenance of public characters. Do not scan and delete a substring
   that looks like private data: an author can type that very substring.
   Verify that all added text belongs to a closed syntax alphabet and
   that the storage spelling cannot affect any public channel. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Selection Operations StringEditor Rendering Rank Balance Bridge
 Restriction NativeEdit ScopeBoundaries SourceLex SourceMarkup MathProgram MathScope
 FormulaWriterProgram FormulaLocation FenceLexer PublicProgram.
Require PublicKernel FenceLookup.

Definition syntax c:=c=9 \/ c=10 \/ c=32 \/ c=33 \/ c=34 \/ c=35 \/ c=36 \/
 c=40 \/ c=41 \/ c=42 \/ c=43 \/ c=45 \/ c=46 \/ c=58 \/ c=60 \/ c=62 \/
 c=91 \/ c=92 \/ c=93 \/ c=95 \/ c=96 \/ c=124 \/ c=126.
Inductive projects:Text->Text->Prop :=
 | copy (s:Text):projects s s
 | mark c:syntax c->projects [] [c]
 | beside a b x y:projects a x->projects b y->projects (a++b) (x++y).

Fixpoint unquote (s:Text):Text :=
 match s with []=>[] | 92::x::t=>x::unquote t | c::t=>c::unquote t end.

(* Neither HTML entities nor storage keywords may be generated as text.
   Keep even their exact order and multiplicity in *authored* input. *)
Definition authoredUnit c :=
 orb (Nat.eqb c 38) (orb (Nat.eqb c 59) (andb (Nat.leb 97 c) (Nat.leb c 122))).
Fixpoint observe (s:Text):Text:=match s with []=>[]
 | c::t=>if authoredUnit c then c::observe t else observe t end.

Definition units image eq s path alt caption count :=
 if image:bool then if eq:bool then repeat s count else repeat (alt++path++caption) count
 else s.

Inductive Content :=
 | Authored (s:Text)
 | Run (image tex fixed display:bool) (s href alt title:Text) (n:nat)
 | WrapLink (inner:Content) (href title:Text)
 | Joined (l r:Content)
 | Punctuation (c:nat) (proof:syntax c).
Fixpoint sourceUnits f:Text:=match f with
 | Authored s=>s
 | Run i e m d s path alt t n=>units i e s path alt t n
 | WrapLink child href title=>sourceUnits child++href++title
 | Joined l r=>sourceUnits l++sourceUnits r
 | Punctuation _ _=>[] end.
Fixpoint output f:Text:=match f with
 | Authored s=>s
 | Run i e m d s path alt t n=>emit i e m d s path alt t n
 | WrapLink child href title=>link (output child) href title
 | Joined l r=>output l++output r
 | Punctuation c _=>[c] end.

Definition external flavor:=match flavor with PrivateMarkdown|PrivateRich=>False|_=>True end.

(* A selected range may cover just one occurrence in a longer Qt fragment.
   Source length never controls the number of emitted formulas or alt texts. *)
Lemma upper a b:a<=b -> Nat.min a b=a.
Proof. revert b. induction a;intros [|b] L;try reflexivity;[inversion L|]. cbn. now rewrite IHa by now apply le_S_n. Qed.
Lemma clip_exact pre span post pos:
 clipped (pre++span++post) pos (pos+length pre) (pos+length pre+length span)=span.
Proof.
 unfold clipped.
 rewrite Balance.max_reverse by apply plus_left.
 rewrite upper by (rewrite !length_app,!assoc;apply plus_left).
 rewrite !sub_plus. destruct (Nat.ltb _ _) eqn:H.
 - apply copy_exact.
 - destruct span;[reflexivity|]. exfalso.
   assert (K:Nat.ltb (pos+length pre) (pos+length pre+length (n::span))=true).
   { apply le_bool. cbn [length]. rewrite <-plus_n_Sm. apply le_n_S,plus_left. }
   congruence.
Qed.
