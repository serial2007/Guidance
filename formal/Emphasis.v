(* No Qt values or parser callbacks. Read an emitted emphasis pair from
   the physical units on both sides of the backtick run, independently
   of the length selected by codeSpan and of every payload unit. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations StringEditor FenceLexer EmphasisProgram ScopeProgram ScopeNative Scopes FieldProgram MathProgram MathScope TableFrameProgram.
Set Implicit Arguments.

(* The first non-star after the optional delete pair must be a tick. *)
Definition readStars d (s:Text) :=
  match s with
  | 96::_=>Some (marks false false d)
  | 42::96::_=>Some (marks false true d)
  | 42::42::96::_=>Some (marks true false d)
  | 42::42::42::96::_=>Some (marks true true d)
  | _=>None end.
Definition readMarks (s:Text) :=
  match s with 126::126::r=>readStars true r | _=>readStars false s end.
Fixpoint backwards (s:Text) :=
  match s with []=>[] | x::xs=>backwards xs++[x] end.

Definition inspect (field:Text) :=
  (readMarks field,readMarks (backwards field)).

(* The physical field writer may retain an arbitrary prefix and suffix,
   e.g. a pre-existing bold fragment and its empty HTML boundary.
   Select only the code fragment, without searching for its spelling. *)
Definition fromField (text:Text) left right :=
  firstn (length text-(left+right)) (skipn left text).

(* Compose the actual computed table position, the owned source
   replacement and a fresh grid lookup. Surrounding fields may contain
   duplicates, unpaired markup and any UTF-16 units. *)

(* The ordinary rich writer emits the inline code directly. It does NOT
   pass its marked text through the repair encoder. Track the unmodified
   run at its absolute position even if its own payload contains pipes,
   unmatched markers, a second occurrence, or several code runs. *)
Definition rawRow left field right :=
  124::(packFields (map encode left)++field++124::packFields (map encode right)).

(* Relate the actual bitwise C++ operations to the normalized bit sum.
   heading controls whether inherited heading weight is authored bold.
   No assumption on the input style, string, selection or zoom. *)
Definition nativeMask m := Nat.lor (Nat.lor (if bold m then 1 else 0)
                                               (if italic m then 2 else 0))
                                  (if strike m then 4 else 0).
Definition testFlag word flag := negb (Nat.eqb (Nat.land word flag) 0).
Definition wrapArgs word := marks (testFlag word 1) (testFlag word 2) (testFlag word 4).

(* For the native (non-repair) path derive both new endpoints from
   the physical separator grammar. Here Interior says that there is no
   additional unquoted column separator. The ambiguous-pipe recovery
   path is a separate theorem in MathScope, not a parser axiom. *)
