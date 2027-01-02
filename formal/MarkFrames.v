(* A complete run closes precisely the frames it opened. For the nested
   writer a star group may have a pending strike, and HTML and link
   frames are barriers. Marks cannot consume a parent of the same kind. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rendering NativeEdit ScopeBoundaries SourceLex
 SourceMarkup SourceLayers FenceLexer StyleFrames.
Require CodeStream.
Set Implicit Arguments.
Definition different c stack :=
 match stack with
 | pending (MarkdownMark d _) _::_=>Nat.eqb d c=false
 | _=>True end.
Definition normal n:=n=1 \/ n=2 \/ n=3.
Definition mark c n o e:=tokenAt (copies n c) (Toggle c n o e).

(* The condition on an outer frame is consumed before descending. *)
Definition balanced (c:nat) ts:=
 forall u st rest,different c (held st) ->
 exists out,scanTokens u st (ts++rest)=scanTokens u out rest /\ held out=held st /\ faults out=faults st.

Definition ink s:=headIs (fun x=>negb (white x)) s.
Definition leftInk prior:=match prior with None=>false|Some x=>negb (white x) end.
