#include "editor/editor.h"

// The driver shares the wire under the external transport theorem.
// Its callers and all product implementations come from different units.
[[gnu::noinline]] bool Editor::codecRoundTrip() {
  auto *live = page->document();
  const auto before = Markdown::snapshotDocument(live);
  const auto wire = Markdown::write(live, page->pureMarkdown);
  QTextDocument decoded;
  decoded.setLayoutEnabled(false);
  importBody(&decoded, wire, {}, Formula::ReadMode::Metadata);
  return sameDocument(before.get(), decoded);
}
