(* Extract only computational dependencies, including transitive calls.
   Keep the reference functions named so an inliner cannot hide a leak. *)
From Corelib Require Import extraction.Extraction.
Require Import LiveEdit LocalRows EditSpecification FencedCommand StringEditor
 SourceDisplay RawSource UnitEffects.
Extraction Language OCaml.
Extraction NoInline send reopen intent expectPayload referenceRows coldInk.
Extraction "live_only.ml" performAll openFile.
Extraction "rows_only.ml" windowRows.
