#pragma once
#include <QTextBlock>
#include <QTextCursor>
#include <QTextDocument>
#include <utility>

namespace EditHistory {
// Qt encodes one paragraph boundary as a single UTF-16 unit. A soft break,
// a frame edge and every kind of authored space have distinct spellings.
enum class TextSpace { Content, BodyIndex, PlainClipboard };
constexpr QChar textUnit(QChar ch, TextSpace space = TextSpace::Content) {
  if (ch == QChar::ParagraphSeparator) return u'\n';
  // The visible body index uses one LF per frame edge. The input mirror
  // keeps the actual edges for structural edits.
  if (space == TextSpace::PlainClipboard && ch == QChar::LineSeparator) return u'\n';
  if (space != TextSpace::Content && (ch == QChar(0xfdd0) || ch == QChar(0xfdd1))) return u'\n';
  return ch;
}
static_assert(textUnit(QChar::ParagraphSeparator) == u'\n' &&
              textUnit(QChar::LineSeparator) == QChar::LineSeparator &&
              textUnit(QChar::Nbsp) == QChar::Nbsp &&
              textUnit(QChar(0xfdd0)) == QChar(0xfdd0) &&
              textUnit(QChar(0xfdd1)) == QChar(0xfdd1) &&
              textUnit(QChar::LineSeparator, TextSpace::BodyIndex) == QChar::LineSeparator &&
              textUnit(QChar::LineSeparator, TextSpace::PlainClipboard) == u'\n' &&
              textUnit(QChar::Nbsp, TextSpace::PlainClipboard) == QChar::Nbsp &&
              textUnit(QChar(0xfdd0), TextSpace::BodyIndex) == u'\n' &&
              textUnit(QChar(0xfdd1), TextSpace::BodyIndex) == u'\n');

// The full snapshot and the bounded input path agree at every position.
// Keep the native bulk read for complete documents, including long files.
inline QString textUnits(QString value, TextSpace space) {
  if (space == TextSpace::Content)
    value.replace(QChar::ParagraphSeparator, textUnit(QChar::ParagraphSeparator));
  else
    for (auto &ch : value) ch = textUnit(ch, space);
  return value;
}
inline QString captureUnits(const QTextDocument *doc, TextSpace space = TextSpace::Content) {
  return textUnits(doc->toRawText(), space);
}

// Both input and replay capture the exact changed UTF-16 range at the
// change boundary. A rectangular QTextCursor is not a linear selection.
// Never retain the widget or borrow its buffer for later serialization.
inline QString captureUnits(const QTextDocument *doc, int at, int count) {
  QString value;
  // characterCount includes a non-editable terminal paragraph marker.
  // Only editableExtent may strip it from a native notification.
  if (!doc || at < 0 || count <= 0 || count > doc->characterCount()-1-at) return value;
  value.reserve(count);
  const int end = at+count;
  for (auto b = doc->findBlock(at); b.isValid() && at < end; b = b.next()) {
    const int boundary = b.position()+b.length()-1;
    const int stop = qMin(boundary, end);
    if (at < stop) {
      if (stop-at >= (b.length()/2)) {
        const auto text = b.text();
        value += QStringView(text).sliced(at-b.position(), stop-at);
        at = stop;
      } else {
        while (at < stop) value += doc->characterAt(at++);
      }
    }
    if (at < end) value += doc->characterAt(at++);
  }
  // Apply the same conversion as a full read, once, after collecting
  // the raw slice. Native block storage need not be pre-normalized.
  return textUnits(std::move(value), TextSpace::Content);
}
inline QString captureSelection(const QTextCursor &cursor) {
  const int first = cursor.selectionStart();
  if (!first && cursor.hasSelection() && cursor.selectionEnd() == cursor.document()->characterCount()-1)
    return captureUnits(cursor.document());
  return captureUnits(cursor.document(), first, cursor.selectionEnd()-first);
}
} // namespace EditHistory
