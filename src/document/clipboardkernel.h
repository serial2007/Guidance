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
constexpr bool opensCode(bool closing,bool pre,bool outside,bool inlineTag) {
  return !closing && (pre || (outside && inlineTag));
}
// Metadata never licenses removal of a line inside the code payload.
constexpr bool caption(bool oneChild,bool cleanEnd,bool heading,bool standalone,
                       bool labelled,bool known,bool agrees) {
  return oneChild && cleanEnd && heading && standalone && (labelled ? agrees : known);
}
constexpr bool lineBefore(bool boundary,bool started,bool priorBreak,bool nextBreak) {
  return boundary && started && !priorBreak && !nextBreak;
}
constexpr bool fitsSlot(bool identical,bool sameField,bool fenced,bool head,bool tail) {
  return identical && sameField && (!fenced || (head && tail));
}
constexpr bool compatibleCode(bool expectedBlock,bool actualBlock,bool sameField,
                              bool sameText,bool hasLabel,bool sameLabel) {
  return expectedBlock==actualBlock && sameField && sameText &&
         (!expectedBlock || !hasLabel || sameLabel);
}
constexpr bool splitBlock(bool survives,bool prose,bool empty) {
  return survives && (!prose || empty);
}
// A fragment writer omits terminal separators. Only a frame with
// an implicit exit and no surviving suffix can supply that row itself.
constexpr bool deferTail(bool empty,bool prose,bool suffix,bool frameExit) {
  return empty && prose && (suffix || !frameExit);
}
static_assert(deferTail(true,true,false,false) && deferTail(true,true,true,true) &&
              !deferTail(true,true,false,true) && !deferTail(true,false,true,false));
enum class FileMode { FileLiteral, FileWeb, FileMarkup, FileText };
constexpr FileMode fileMode(bool literal,bool asSource,bool html,bool markdown,bool fenced) {
  return literal || asSource ? FileMode::FileLiteral : html ? FileMode::FileWeb :
         markdown || fenced ? FileMode::FileMarkup : FileMode::FileText;
}
constexpr bool hasContent(Size size) { return 0ULL < size; }
constexpr bool multiImagePreview(Size count) { return 1ULL < count; }
constexpr bool offerFiles(Size count, bool prose) {
  return multiImagePreview(count) || (count==1ULL && prose);
}
static_assert(!offerFiles(0,true) && !offerFiles(1,false) && offerFiles(1,true) &&
              !multiImagePreview(1) && multiImagePreview(2) && offerFiles(2,false));
} // namespace ClipboardKernel
