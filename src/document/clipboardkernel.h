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
// The plain alternative of a browser grid is often TSV. Its presence
// says nothing about whether the structured owner has been delivered.
constexpr bool externalMarkup(bool markdownMode, bool plainEmpty, bool imageOnly, bool grid) {
  return markdownMode && (grid || (plainEmpty && !imageOnly));
}
static_assert(externalMarkup(true,false,false,true) && !externalMarkup(false,false,false,true) &&
              !externalMarkup(true,false,false,false) && !externalMarkup(true,true,true,false));
constexpr bool hasContent(Size size) { return 0ULL < size; }
constexpr bool multiImagePreview(Size count) { return 1ULL < count; }
constexpr bool offerFiles(Size count, bool prose) {
  return multiImagePreview(count) || (count==1ULL && prose);
}
static_assert(!offerFiles(0,true) && !offerFiles(1,false) && offerFiles(1,true) &&
              !multiImagePreview(1) && multiImagePreview(2) && offerFiles(2,false));
} // namespace ClipboardKernel
