#pragma once
#include "document/rawcode.h"
#include "editor/clipboardinput.h"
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
  QPointer<QProgressDialog> dialog;
  bool started = false;
  QElapsedTimer elapsed;
  QPointer<QWidget> previousFocus;
public:
  BatchProgress(QWidget *owner, QString label, int size, bool enabled,
                QString title = QStringLiteral("全部替换")) {
    if (!enabled)
      return;
    previousFocus = QApplication::focusWidget();
    started = true;
    dialog = new QProgressDialog(label, QStringLiteral("取消"), 0, qMax(1, size), owner);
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
    delete dialog.data();
    if (owner && owner->isVisible())
      owner->window()->activateWindow();
    if (previousFocus && previousFocus->isVisible() && previousFocus->isEnabled())
      previousFocus->setFocus(Qt::OtherFocusReason);
  }
  // Close the modal window before switching entries. Flush the platform's
  // activation notification while the preflight revision guard is still live.
  bool finish() {
    if (!dialog)
      return !started;
    const bool ready = advance(dialog->maximum(), true);
    close();
    QApplication::processEvents(QEventLoop::ExcludeUserInputEvents, 4);
    return ready;
  }
  // QMimeData may fetch data lazily and pump events, even for a single
  // character. Never return a borrowed clipboard pointer to a consumer.
  template<class Edit>
  static bool preparePaste(Edit *editor, const QMimeData *input, QMimeData &copy,
                           const ClipboardInput::Target<Edit> &target) {
    QPointer<const QMimeData> mime(input);
    if (!mime || !target.current()) return false;
    const auto formats = mime->formats();
    if (!mime) return false;
    const bool hasText = mime->hasText();
    if (!mime) return false;
    const auto plain = hasText ? mime->text() : QString();
    if (!mime) return false;
    const bool hasHtml = mime->hasHtml();
    if (!mime) return false;
    const auto html = hasHtml ? mime->html() : QString();
    if (!mime) return false;
    const auto md = mime->data("text/markdown");
    if (!mime) return false;
    const auto rich = mime->data("application/x-guidance-rich");
    if (!mime) return false;
    const bool urls = mime->hasUrls();
    if (!mime) return false;
    if (urls) copy.setUrls(mime->urls());
    if (!mime) return false;
    // A native mixed selection already has its individual files and
    // embedded HTML. Do not rasterize the single-image fallback on paste.
    const bool portable = !rich.isEmpty() && copy.urls().size()>1;
    const bool pixels = !portable && mime->hasImage();
    if (!mime) return false;
    if (pixels) copy.setImageData(mime->imageData());
    if (!mime) return false;
    if (!md.isEmpty() || formats.contains("text/markdown"))
      copy.setData("text/markdown", md);
    if (!rich.isEmpty() || formats.contains("application/x-guidance-rich"))
      copy.setData("application/x-guidance-rich", rich);
    for (const auto &format : formats) {
      if ((!portable && format.startsWith("image/", Qt::CaseInsensitive)) || format == "application/x-guidance-base" ||
          (format == "application/x-guidance-markdown" && !rich.isEmpty()) ||
          !format.compare("application/x-qt-windows-mime;value=\"PNG\"", Qt::CaseInsensitive) ||
          !format.compare("application/x-qt-windows-mime;value=\"HTML Format\"", Qt::CaseInsensitive)) {
        copy.setData(format, mime->data(format));
        if (!mime) return false;
      }
    }
    if (hasHtml) copy.setHtml(html);
    if (!target.current()) return false;

    // Saturate before adding. No int conversion of a clipboard length.
    constexpr qsizetype threshold = 32768;
    const bool large = qMin(threshold,plain.size()) + qMin(threshold,html.size()) +
                       qMin(threshold,md.size()) + qMin(threshold,rich.size()) >= threshold;
    if (!large) {
      if (hasText) copy.setText(plain);
    } else {
      BatchProgress progress(editor->window(), "正在准备粘贴文本…", 1000, true, "粘贴");
      if (!progress.advance(0, true)) return false;
      if (hasText) {
        QString normalized;
        normalized.reserve(plain.size());
        for (qsizetype i = 0; i < plain.size();) {
          qsizetype end = i + qMin(qsizetype(8192),plain.size()-i);
          if (end < plain.size() && plain.at(end-1) == '\r' && plain.at(end) == '\n')
            ++end;
          normalized += RawCode::normalized(plain.mid(i, end-i));
          i = end;
          if (!progress.advance(int(999.0 * i / plain.size()))) return false;
        }
        copy.setText(normalized);
      }
      if (!progress.advance(1000, true)) return false;
    }
    return target.current();
  }
  void setLabel(const QString &label) {
    if (dialog)
      dialog->setLabelText(label);
  }
  bool advance(int value, bool force = false) {
    if (!dialog)
      return !started;
    if (dialog->wasCanceled())
      return false;
    if (!force && elapsed.elapsed() < 12)
      return true;
    dialog->setValue(qMin(dialog->maximum(), value));
    QApplication::processEvents(QEventLoop::AllEvents, 4);
    elapsed.restart();
    return dialog && !dialog->wasCanceled();
  }
};
