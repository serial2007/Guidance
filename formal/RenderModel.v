(* Logical Render. Render never receives a writable application object.
   The live port consumes physical rows provided by a command, not the
   saved string. The file reader has no access to that row stream. *)
From Corelib Require Import Lists.ListDef.
Require Import EditRender Kernel Rendering StringEditor RawSource
 ContainerProgram ContainerRepairProgram ScopeNative Scopes ScopeBoundaries
 DirectUpdate SourceLayers SourceWindow SourceDisplay UnitEffects MarkdownGrammar RenderPolicy.
Set Implicit Arguments.

(* The values sent to a painter are expressions over the actual base and
   the requested factor. No step multiplies a previously zoomed value.
   A concrete font engine evaluates these expressions on its device. *)
Inductive Metric := Missing | Intrinsic | AtScale (basis factor:nat).
Inductive Object := Glyph | Bitmap (w h:nat) | Formula (size:nat).
Record Face := faceOf {
  token:Object; points:nat; auto:bool; fitted:bool; authored:Text
}.
Record Placement := placed {
  owner:Face; size:Metric; dimensions_:option (Metric*Metric)
}.
Definition dimension n factor :=
 match n with 0=>Intrinsic | S _=>AtScale n factor end.
Definition scaledFormat f paragraph inherited factor :=
 let image:=match token f with Glyph=>false | _=>true end in
 let p:=if inheritedSize (auto f) paragraph image (fitted f)
        then inherited else points f in
 placed f (if Nat.eqb p 0 then Missing else AtScale p factor)
 (if objectRun paragraph image then
   match token f with
   | Bitmap w h=>Some (dimension w factor,dimension h factor)
   | Formula n=>let m:=dimension (if auto f then inherited else n) factor in Some (m,m)
   | Glyph=>None end
  else None).
Definition scaleFormats runs inherited factor :=
 map (fun r=>scaledFormat (fst r) (snd r) inherited factor) runs.
Definition zoom p paragraph inherited factor := scaledFormat (owner p) paragraph inherited factor.
Theorem scale_without_drift f marker base first last :
 zoom (scaledFormat f marker base first) marker base last=scaledFormat f marker base last.
Proof. reflexivity. Qed.
Theorem source_survives runs inherited factor :
 map owner (scaleFormats runs inherited factor)=map (@fst Face bool) runs.
Proof. induction runs;[reflexivity|]. unfold scaleFormats in *;cbn [map]. f_equal;assumption. Qed.
Theorem paragraph_has_no_object f base factor :
 dimensions_ (scaledFormat f true base factor)=None.
Proof. destruct f as [obj];destruct obj;reflexivity. Qed.
Theorem aligned j l old :
 alignment j l old=if j then Justify else if l then if old then Keep else Left else Keep.
Proof. destruct j,l,old;reflexivity. Qed.
Definition lineGrid positive valid old fixed := if Kernel.grid positive valid then fixed else old : nat.
Theorem line_grid positive valid old fixed :
 lineGrid positive valid old fixed=if positive then if valid then fixed else old else old.
Proof. destruct positive,valid;reflexivity. Qed.
Theorem sample w h x y :
 canReduce w h x y=true <-> w=true /\ h=true /\ x=true /\ y=true.
Proof. destruct w,h,x,y;cbn;intuition discriminate. Qed.
Theorem ready w h x y :
 dimensions w h x y=true <-> w=true /\ h=true /\ x=true /\ y=true.
Proof. destruct w,h,x,y;cbn;intuition discriminate. Qed.

Record Render := view { parameters:Config; cache:Scans; shown:Frame }.
Definition direct c rows oldCache previous tiles :=
 let syntax:=decideRows horizontal beginScope rows in
 let reused:=update perform jobEq true (jobs syntax) oldCache in
 let ps:=collect reused in
 let status:=recover (masks previous) (renew previous (map partUnit ps)) in
 let keys:=requests c syntax ps status in
 view c reused (frame syntax ps status (update emitPaint sameItem c keys tiles)).
Definition freshView c s :=
 view c (EditRender.fresh perform true (jobs (fromString s))) (reopen c s).
Definition initialize c s := direct c (physical (units s)) [] [] [].
Definition refresh c rows old :=
 direct c rows (cache old) (decisions (shown old))
     (if configEq (parameters old) c then rendered (shown old) else []).
Theorem direct_rows c rows oldJobs oldUnits oldKeys :
 direct c rows (EditRender.fresh perform true oldJobs)
    (parseUnits oldUnits) (EditRender.fresh emitPaint c oldKeys)=
 let raw:=referenceRows beginScope rows in
 let ps:=documentParts raw in
 let status:=paintFirst false [] (Scopes.blocks 0 0 (map partUnit ps)) in
 view c (EditRender.fresh perform true (jobs raw))
    (frame raw ps status (EditRender.fresh emitPaint c (requests c raw ps status))).
Proof.
 unfold direct. rewrite raw_roles,scanner_refinement,recover_any,renew_matches_independent.
 now rewrite !local_equals_fresh.
Qed.
Theorem initial_exact c s : initialize c s=freshView c s.
Proof. exact (direct_rows c (physical (units s)) [] [] []). Qed.
Theorem refresh_exact c previous old next :
 refresh c (physical (units next)) (freshView previous old)=freshView c next.
Proof.
 unfold refresh. cbn [freshView parameters cache shown].
 unfold reopen at 1 2. cbn [decisions rendered].
 rewrite <-joined_damage. destruct (configEq previous c) as [->|N].
 - apply direct_rows.
 - exact (direct_rows c _ _ _ []).
Qed.
Theorem grammar_frame c s :
 let t:=recognize s in let f:=shown (initialize c s) in
 structural f=classifiedSource s /\ sections f=fragments t /\
 decisions f=votes t /\ tape f=coldInk c s.
Proof.
 rewrite initial_exact. cbn [freshView shown]. rewrite readback.
 unfold recognize,sourceBlocks,classifiedSource,reopen,fromString.
 rewrite raw_roles. cbn [structural sections decisions finish fragments votes].
 rewrite <-joined_damage. repeat split.
Qed.
Print Assumptions grammar_frame.
Print Assumptions refresh_exact.
