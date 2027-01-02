(* The writer flushes on a change of destination or title. An empty
   destination is distinguishable from an ordinary text fragment. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Operations Rank SourceLex SourceMarkup
 AnchorWireProgram AnchorObjects AnchorStream CodeStream ImageTarget.
Set Implicit Arguments.

Record Link := link { path:Text; title:Text; items:list Element }.
Definition raw x := write (path x) (title x) (items x).
Definition key x := (path x,title x,map expected (items x)).
Definition wire (xs:list Link) := flat_map raw xs.
Definition render refs (t:Token) :=
 match instruction t with
 | LinkText label url caption=>Some (url,caption,flat_map readValue (tokens refs label))
 | _=>None end.
Definition readAll refs s := map (render refs) (tokens refs s).
Lemma one refs prior x tail :
 nextToken refs prior (raw x++tail)=take (length (raw x))
   (LinkText (assemble (items x)) (path x) (title x)).
Proof. unfold raw,write. rewrite forward. apply decode_outer,safe_sequence. Qed.
Lemma raw_nonempty x : raw x<>[].
Proof. discriminate. Qed.

(* No target or caption outside this range is silently repurposed.
   This includes deletion and two adjacent occurrences of the same URL. *)

(* A literal '!' followed by a link must never introduce an image.
   Only the comment is discarded. The inner label is still parsed from
   the complete raw input, with no externally chosen offset. *)
