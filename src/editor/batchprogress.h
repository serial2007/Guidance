#pragma once
#include "document/rawcode.h"
#include <QApplication>
#include <QMimeData>
#include <QTextDocument>
#include <QElapsedTimer>
#include <QProgressDialog>
#include <QPointer>
#include <memory>

// A cancellation point is always before publication. No event delivery
// inside an edit block, while holding a writable cursor or between files
// that have already been changed.
class BatchProgress {
  std::unique_ptr<QProgressDialog> dialog;
  QElapsedTimer elapsed;
  QPointer<QWidget> previousFocus;
public:
  BatchProgress(QWidget *owner, QString label, int size, bool enabled,
                QString title = QStringLiteral("全部替换")) {
    if (!enabled)
      return;
    previousFocus = QApplication::focusWidget();
    dialog = std::make_unique<QProgressDialog>(label, QStringLiteral("取消"), 0, qMax(1, size), owner);
    dialog->setObjectName("guidanceBatchProgress");
    dialog->setWindowTitle(title);
    dialog->setWindowModality(Qt::WindowModal);
    dialog->setAutoClose(false);
    dialog->setAutoReset(false);
    dialog->setMinimumDuration(0);
    dialog->setValue(0);
    dialog->show();
    elapsed.start();
  }
  ~BatchProgress() { close(); }
  void close() {
    if (!dialog)
      return;
    QPointer<QWidget> owner = dialog->parentWidget();
    dialog.reset();
    if (owner && owner->isVisible())
      owner->window()->activateWindow();
    if (previousFocus && previousFocus->isVisible() && previousFocus->isEnabled())
      previousFocus->setFocus(Qt::OtherFocusReason);
  }
  // Close the modal window before switching entries. Flush the platform's
  // activation notification while the preflight revision guard is still live.
  bool finish() {
    if (!dialog)
      return true;
    const bool ready = advance(dialog->maximum(), true);
    close();
    QApplication::processEvents(QEventLoop::ExcludeUserInputEvents, 4);
    return ready;
  }
  // The clipboard belongs to the OS. Snapshot every flavor used by the
  // paste handlers before a dialog can process a clipboardChanged event.
  // No image storage, input grant or undo block is opened during preparation.
  template<class Edit>
  static const QMimeData *preparePaste(Edit *editor, const QMimeData *mime, QMimeData &copy) {
    if (!mime || editor->isReadOnly())
      return nullptr;
    const bool hasText = mime->hasText();
    const auto plain = hasText ? mime->text() : QString();
    const auto html = mime->hasHtml() ? mime->html() : QString();
    const auto md = mime->data("text/markdown");
    const auto rich = mime->data("application/x-guidance-rich");
    const qint64 size = plain.size()+html.size()+md.size()+rich.size();
    if (size < 32768)
      return mime;
    QPointer<QTextDocument> original = editor->document();
    const int revision = original->revision();
    const int anchor = editor->textCursor().anchor(), position = editor->textCursor().position();
    if (mime->hasUrls())
      copy.setUrls(mime->urls());
    if (mime->hasImage())
      copy.setImageData(mime->imageData());
    if (mime->hasFormat("text/markdown"))
      copy.setData("text/markdown", md);
    if (mime->hasFormat("application/x-guidance-rich"))
      copy.setData("application/x-guidance-rich", rich);
    for (const auto &format : mime->formats()) {
      if (format.startsWith("image/", Qt::CaseInsensitive) || format == "application/x-guidance-base" ||
          !format.compare("application/x-qt-windows-mime;value=\"PNG\"", Qt::CaseInsensitive) ||
          !format.compare("application/x-qt-windows-mime;value=\"HTML Format\"", Qt::CaseInsensitive))
        copy.setData(format, mime->data(format));
    }
    if (mime->hasHtml())
      copy.setHtml(html);
    {
      BatchProgress progress(editor->window(), "正在准备粘贴文本…", 1000, true, "粘贴");
      if (!progress.advance(0, true))
        return nullptr;
      if (hasText) {
        QString normalized;
        normalized.reserve(plain.size());
        for (int i = 0; i < plain.size();) {
          int end = qMin(i+8192, int(plain.size()));
          if (end < plain.size() && plain.at(end-1) == '\r' && plain.at(end) == '\n')
            ++end;
          normalized += RawCode::normalized(plain.mid(i, end-i));
          i = end;
          if (!progress.advance(int(qint64(i)*999 / plain.size())))
            return nullptr;
        }
        copy.setText(normalized);
      }
      if (!progress.advance(1000, true))
        return nullptr;
    }
    if (!original || original != editor->document() || revision != original->revision() ||
        editor->isReadOnly() || editor->textCursor().anchor() != anchor || editor->textCursor().position() != position)
      return nullptr;
    return &copy;
  }
  void setLabel(const QString &label) {
    if (dialog)
      dialog->setLabelText(label);
  }
  bool advance(int value, bool force = false) {
    if (!dialog)
      return true;
    if (dialog->wasCanceled())
      return false;
    if (!force && elapsed.elapsed() < 12)
      return true;
    dialog->setValue(qMin(dialog->maximum(), value));
    QApplication::processEvents(QEventLoop::AllEvents, 4);
    elapsed.restart();
    return !dialog->wasCanceled();
  }
};
