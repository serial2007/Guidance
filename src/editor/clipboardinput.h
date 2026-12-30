#pragma once
#include "document/clipboardkernel.h"
#include <QMimeData>
#include <QPointer>
#include <QStringDecoder>
#include <QTextCursor>
#include <QTextDocument>

namespace ClipboardInput {
// Bind before touching a lazy clipboard owner or showing a modal window.
// QPointer protects lifetime, not identity after document replacement.
// A content notification is sticky: edit followed by undo does not renew
// the grant. Qt can increment revision() for a syntax-only layout pass.
template<class Edit> class Target final {
  QPointer<Edit> editor;
  QPointer<QTextDocument> original;
  const int anchor, position;
  const bool visible;
  bool unchanged;
  QObject observer;
public:
  explicit Target(Edit *view)
      : editor(view), original(view->document()), anchor(view->textCursor().anchor()),
        position(view->textCursor().position()), visible(view->isVisible()),
        unchanged(!view->isReadOnly()) {
    QObject::connect(original, &QTextDocument::contentsChange, &observer,
                     [this](int, int removed, int added) {
                       if (removed || added) unchanged = false;
                     });
  }
  bool current() const {
    if (!editor || !original) return false;
    const auto cursor = editor->textCursor();
    return ClipboardKernel::clipboardTarget(
        original == editor->document(), unchanged, !editor->isReadOnly(),
        visible == editor->isVisible(), anchor == cursor.anchor(), position == cursor.position());
  }
};

// A clipboard selection has no file signature. Preserve an initial U+FEFF
// and prefer another offered text flavor over undecodable Markdown bytes.
inline QString markdown(const QMimeData *data) {
  const auto bytes = data->data("text/markdown");
  if (bytes.isEmpty()) return {};
  QStringDecoder decode(QStringDecoder::Utf8, QStringConverter::Flag::Stateless |
                                             QStringConverter::Flag::ConvertInitialBom);
  const QString result = decode(bytes);
  return decode.hasError() ? QString() : result;
}
} // namespace ClipboardInput
