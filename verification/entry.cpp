#include "editor/editor.h"
#include "wire.h"

// These adapters are linked only into the verifier. fileVersion executes
// the production writeback, including incremental, recovery and indexed
// paths. No second full export substitutes for the result of that call.
[[gnu::noinline]] GuidanceObservation::Wire Editor::codecPublish(QTextDocument *displayed) {
  const auto base=displayed->baseUrl();
  const auto version=fileVersion();
  return {version.text(),version.rich(),base};
}

// Only transport is external. Start the normal body renderer from the
// delivered root, without invoking filesystem, recovery or window I/O.
// This consumes the isolated editor used by the observation driver.
[[gnu::noinline]] QTextDocument *Editor::codecDisplay(const GuidanceObservation::Wire &wire) {
  page->document()->setBaseUrl(wire.base);
  SourceEdit::Edit::load(committed,RawCode::normalized(wire.text),wire.rich);
  render();
  return page->document();
}

[[gnu::noinline]] bool Editor::codecRoundTrip() {
  auto *live=page->document();
  const auto before=Markdown::snapshotDocument(live);
  // Resolve the snapshot pointer before publication. Nothing may run
  // between the decoder's normal continuation and reading its result.
  const auto *frozen=before.get();
  const auto wire=codecPublish(live);
  auto *display=codecDisplay(wire);
  return sameDocument(frozen,*display);
}
