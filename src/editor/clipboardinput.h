#pragma once
#include "document/clipboardkernel.h"
#include "document/dropkernel.h"
#include <QMimeData>
#include <QPointer>
#include <QStringDecoder>
#include <QTextCursor>
#include <QTextDocument>

namespace ClipboardInput {
// A drop may enter a nested event loop before it obtains write authority.
// Observe actual insertion only inside a granted commit.
struct Delivery final {
  QObject observer;
  bool issued=false;
  void arm(QTextDocument *document,int point) {
    QObject::connect(document,&QTextDocument::contentsChange,&observer,
                     [this,point](int pos,int removed,int added) {
      if (DropKernel::receipt(point,pos,removed,added)) issued=true;
    });
  }
};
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
  Delivery *delivery;
  QObject observer;
public:
  explicit Target(Edit *view,Delivery *drop=nullptr)
      : editor(view), original(view->document()), anchor(view->textCursor().anchor()),
        position(view->textCursor().position()), visible(view->isVisible()),
        unchanged(!view->isReadOnly()),delivery(drop) {
    QObject::connect(original, &QTextDocument::contentsChange, &observer,
                     [this](int, int removed, int added) {
                       if (removed || added) unchanged = false;
                     });
  }
  void committing() const { if (delivery && original) delivery->arm(original,position); }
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
  // A public Markdown projection can lose structure not owned by
  // standard Markdown. Only a native rich selection has a storage copy.
  auto bytes=data->hasFormat("application/x-guidance-rich")
      ? data->data("application/x-guidance-markdown") : QByteArray();
  if (bytes.isEmpty()) bytes=data->data("text/markdown");
  if (bytes.isEmpty()) return {};
  QStringDecoder decode(QStringDecoder::Utf8, QStringConverter::Flag::Stateless |
                                             QStringConverter::Flag::ConvertInitialBom);
  const QString result = decode(bytes);
  return decode.hasError() ? QString() : result;
}
} // namespace ClipboardInput
