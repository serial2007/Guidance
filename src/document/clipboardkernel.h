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
constexpr bool multiImagePreview(Size count) { return 1ULL < count; }
constexpr bool offerFiles(Size count, bool prose) {
  return multiImagePreview(count) || (count==1ULL && prose);
}
static_assert(!offerFiles(0,true) && !offerFiles(1,false) && offerFiles(1,true) &&
              !multiImagePreview(1) && multiImagePreview(2) && offerFiles(2,false));
} // namespace ClipboardKernel
