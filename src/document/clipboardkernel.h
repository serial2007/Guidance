#pragma once

// Pure decisions shared by source and body clipboard commands. Their
// compiler expressions are imported by formal/check.py (PasteInput.v).
namespace ClipboardKernel {
using Size = unsigned long long;
constexpr bool clipboardTarget(bool sameDocument, bool stable, bool writable,
                               bool sameView, bool anchor, bool focus) {
  return sameDocument && stable && writable && sameView && anchor && focus;
}
constexpr bool preferSource(bool prefer, bool literal, bool plain, bool markdown) {
  return markdown && (!plain || (prefer && !literal));
}
constexpr bool importContent(bool prefer, bool literal, bool plain, bool markdown, bool internal) {
  return !literal && (prefer || !plain) && (!markdown || internal);
}
constexpr bool hasContent(Size size) { return 0ULL < size; }
} // namespace ClipboardKernel
