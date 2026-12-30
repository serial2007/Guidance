(* Specification of the direct publication boundary. Independent of
   parse order in the compiler, preserve order WITHIN each caller.
   A label is a wire name, not the value carried on that wire. *)
From Corelib Require Import Lists.ListDef Init.Byte.
Require Import EditRender.
Inductive Caller :=
 | CliBody | FinishWidths | Frozen | Materialize | Slice | HistoryCallbacks
 | Author | TableCommand | TableFormats | ReplaceBody | ConvertBody
 | OwnedBody | SourceGaps | Flush | LoadSnapshot | Follow.
Inductive Port := Begin | Stage | Mapped | Commit | Gaps | Load | Reload | Restore | Apply.
Inductive Node := NoReceiver | MainEdit | RetryEdit | AlignedEdit.
Record Label := label { bytes:list byte }.
Declare Scope wire_scope.
Delimit Scope wire_scope with wires.
String Notation Label label bytes : wire_scope.
Open Scope wire_scope.
Record Connection := pin {
 port:Port; receiver:Node; arguments:Label; condition:Label
}.
Definition expected (caller:Caller) : list Connection :=
 match caller with
 | CliBody=>
   pin Load NoReceiver "document old rich" "changed"::
   pin Begin MainEdit "document origins next.size() nullptr" "changed"::
   pin Stage MainEdit "next" "changed condition not"::
   pin Commit MainEdit "std::move(nextRich)" "changed condition ||!edit.stage(next) not"::[]
 | FinishWidths=>
   pin Begin MainEdit "committed command next.size() nullptr" ""::
   pin Stage MainEdit "next" "condition"::
   pin Commit MainEdit "html" "condition &&edit.stage(next)"::[]
 | Frozen=>
   pin Begin MainEdit "document snapshot->origins snapshot->size nullptr" ""::
   pin Stage MainEdit "*next" "return"::
   pin Commit MainEdit "companion.value_or(QString())" "return &&edit.stage(*next)"::[]
 | Materialize=>
   pin Load NoReceiver "local snapshot->origins.text {}" ""::[]
 | Slice=>
   pin Begin MainEdit "committed command next.size() nullptr" ""::
   pin Stage MainEdit "next" "return"::
   pin Commit MainEdit "std::move(rich)" "return &&edit.stage(next)"::[]
 | HistoryCallbacks=>
   pin Restore NoReceiver "local basis.source" "lambda:resolveInput condition not"::
   pin Restore NoReceiver "committed saved" "lambda:restored condition not"::[]
 | Author=>
   pin Apply NoReceiver "Host committed base *plan std::move(value) encode projectInput" "return"::[]
 | TableCommand=>
   pin Begin MainEdit "committed command candidate->size() nullptr" ""::
   pin Stage MainEdit "*candidate" "condition not"::
   pin Commit MainEdit "{}" "condition ||!edit.stage(*candidate) not"::[]
 | TableFormats=>
   pin Begin MainEdit "committed command result->size() nullptr" ""::
   pin Stage MainEdit "*result" "return"::
   pin Commit MainEdit "{}" "return &&edit.stage(*result)"::[]
 | ReplaceBody=>
   pin Restore NoReceiver "committed version" "condition not"::[]
 | ConvertBody=>
   pin Begin MainEdit "committed selected selected.text.size() &map" ""::
   pin Stage MainEdit "next.markdown" "condition not"::
   pin Commit MainEdit "next.html" "condition"::[]
 | OwnedBody=>
   pin Gaps NoReceiver "Host committed bodyBaseline.visible text.size() &map rich bodyGapSpelling" "return"::[]
 | SourceGaps=>
   pin Gaps NoReceiver "Host committed origins current.size() nullptr rich rebase" "return"::[]
 | Flush=>
   pin Begin MainEdit "committed sourceEdits current.size() nullptr" "pending source"::
   pin Stage MainEdit "body" "pending source condition not"::
   pin Commit MainEdit "rich" "pending source condition ||!edit.stage(body) not"::
   pin Mapped MainEdit "Host projected.source cellProposal" "pending body lambda:saveBody exact lambda:stage if:literalCells return"::
   pin Stage MainEdit "projected.source" "pending body lambda:saveBody exact lambda:stage return"::
   pin Begin MainEdit "committed bodyBaseline.visible text.size() &map" "pending body lambda:saveBody exact"::
   pin Commit MainEdit "rich" "pending body lambda:saveBody exact if:stage(edit) condition"::
   pin Begin RetryEdit "committed *narrowed text.size() &map" "pending body lambda:saveBody exact cells narrowed"::
   pin Commit RetryEdit "hasStyles(projected.source)?QString():nextHtml" "pending body lambda:saveBody exact cells narrowed condition &&stage(retry)"::
   pin Begin RetryEdit "committed bodyBaseline.visible text.size() &*precise" "pending body lambda:saveBody exact plain precise"::
   pin Stage RetryEdit "projected.source" "pending body lambda:saveBody exact plain precise condition"::
   pin Commit RetryEdit "{}" "pending body lambda:saveBody exact plain precise condition &&retry.stage(projected.source)"::
   pin Begin MainEdit "committed bodyBaseline.visible text.size() &map" "pending body lambda:saveBody if:cells loop"::
   pin Stage MainEdit "*local" "pending body lambda:saveBody if:cells loop normal"::
   pin Mapped MainEdit "Host *local proposal" "pending body lambda:saveBody if:cells loop escaped"::
   pin Commit MainEdit "hasStyles(*local)?QString():nextHtml" "pending body lambda:saveBody if:cells loop condition &&staged"::
   pin Begin AlignedEdit "committed bodyBaseline.visible text.size() &map" "pending body lambda:saveBody formatting realign"::
   pin Stage AlignedEdit "exported" "pending body lambda:saveBody formatting realign condition"::
   pin Commit AlignedEdit "nextHtml" "pending body lambda:saveBody formatting realign condition &&aligned.stage(exported)&&SourceFormat::balancedStyles(exported)&&rendersAsEdited(exported,exported)"::
   pin Begin RetryEdit "committed bodyBaseline.visible text.size() &map" "pending body lambda:saveBody formatting"::
   pin Stage RetryEdit "*local" "pending body lambda:saveBody formatting condition &&local&&*local!=markdown&&SourceFormat::balancedStyles(*local)&&rendersAsEdited(*local,exported)"::
   pin Commit RetryEdit "{}" "pending body lambda:saveBody formatting condition &&local&&*local!=markdown&&SourceFormat::balancedStyles(*local)&&rendersAsEdited(*local,exported)&&retry.stage(*local)"::[]
 | LoadSnapshot=>
   pin Reload NoReceiver "Host committed normalized rich saved body.contains('\r')&&singles" "if:external"::
   pin Load NoReceiver "committed normalized rich" "else:external"::[]
 | Follow=>
   pin Reload NoReceiver "Host committed version.text() version.rich() &version !originalEndings.isNull()" "sameVersion"::[]
 end.
