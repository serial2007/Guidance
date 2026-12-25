#pragma once
#include "document/dictionary.h"
#include "editor/overlay.h"
#include "editor/readingedit.h"
#include "editor/writingpage.h"
#include <QFontDatabase>
#include <QFrame>
#include <QHBoxLayout>
#include <QLabel>
#include <QPointer>
#include <QPushButton>
#include <QScopedValueRollback>
#include <QTextBrowser>
#include <QVBoxLayout>
#include <QtMath>

// A viewport child. Only explicit user resizing changes the preferred size.
class DictionaryPanel : public Rendering::OverlayWidget<QFrame, Rendering::Overlay::Layer::Dictionary> {
  WritingPage *page;
  QPointer<const ReadingEdit> readingEdit;
  QPointer<QWidget> upperPanel;
  QLabel *caption = new QLabel("词典");
  QLabel *headword = new QLabel;
  QLabel *reading = new QLabel;
  QLabel *partOfSpeech = new QLabel;
  QTextBrowser *body = new QTextBrowser;
  QPushButton *closeButton = new QPushButton("关闭");
  QVBoxLayout *box = nullptr;
  QHBoxLayout *headerRow = nullptr;
  bool mode = false;
  bool placing = false;
  QString lastText;
  QFont japanese;
  QSize preferred = preferences().value("dictionary/size", QSize(560, 150)).toSize();
  Qt::Edges resizing;
  QPoint dragOrigin;
  QSize dragSize;
  QRect covered;

  // A scroll can copy pixels from behind the opaque panel before Qt moves
  // its child widgets. Damage the exposed part in document coordinates.
  void updateCoverage() {
    const auto offset = page->documentOffset();
    const QRect next = isHidden() ? QRect() : geometry().translated(offset);
    if (next != covered) {
      const auto exposed = QRegion(covered).subtracted(next).translated(-offset);
      covered = next;
      if (!exposed.isEmpty())
        page->viewport()->update(exposed);
    }
  }

  // QWidget geometry already accounts for the device pixel ratio. Store the
  // remaining logical DPI scaling at 96 dpi, independent of document zoom.
  qreal scale() const { return logicalDpiY() / 96.; }
  Qt::Edges edgesAt(QPoint pos) const {
    Qt::Edges edges;
    if (pos.x() >= width() - 8)
      edges |= Qt::RightEdge;
    if (pos.y() >= height() - 8)
      edges |= Qt::BottomEdge;
    return edges;
  }
  void resizeTo(QPoint pos) {
    const auto delta = pos - dragOrigin;
    const auto bounds = page->viewport()->rect();
    const auto limit = textArea(bounds);
    if (resizing.testFlag(Qt::RightEdge))
      preferred.setWidth(qMax(240, qRound(qMin(limit.width(), dragSize.width() + delta.x()) / scale())));
    if (resizing.testFlag(Qt::BottomEdge))
      preferred.setHeight(qMax(84, qRound(qMin(bounds.height() - 8, dragSize.height() + delta.y()) / scale())));
    place(false);
  }
  void setWordFonts(const QString &word) {
    const bool japaneseWord = std::any_of(word.cbegin(), word.cend(), [](QChar ch) {
      return ch.script() == QChar::Script_Han || ch.script() == QChar::Script_Hiragana ||
             ch.script() == QChar::Script_Katakana;
    });
    auto face = japaneseWord ? japanese : font();
    reading->setFont(face);
    face.setPointSizeF(face.pointSizeF() + 3);
    face.setWeight(QFont::DemiBold);
    headword->setFont(face);
  }

  static QFont japaneseFont(const QFont &base) {
    QStringList preferred{QStringLiteral("Noto Sans CJK JP"), QStringLiteral("Noto Sans JP"),
                          QStringLiteral("Source Han Sans JP"), QStringLiteral("Yu Gothic"),
                          QStringLiteral("Meiryo"), QStringLiteral("Hiragino Sans"),
                          QStringLiteral("Hiragino Kaku Gothic ProN"), QStringLiteral("IPAexGothic"),
                          QStringLiteral("TakaoGothic"), QStringLiteral("Noto Serif CJK JP")};
    const QString configured = preferences().value("japaneseFont").toString();
    if (!configured.isEmpty())
      preferred.prepend(configured);
    const QStringList installed = QFontDatabase::families();
    QString family;
    for (const QString &candidate : preferred)
      if (!candidate.isEmpty() && installed.contains(candidate)) {
        family = candidate;
        break;
      }
    if (family.isEmpty()) {
      const QStringList japanese = QFontDatabase::families(QFontDatabase::Japanese);
      if (!japanese.isEmpty())
        family = japanese.first();
    }
    QFont font = base;
    if (!family.isEmpty())
      font.setFamilies({family});
    font.setStyleHint(QFont::SansSerif);
    return font;
  }
  void styleButton(QPushButton *button) {
    button->setCursor(Qt::PointingHandCursor);
    button->setFocusPolicy(Qt::NoFocus);
    button->setAutoDefault(false);
    button->setDefault(false);
    button->setFixedHeight(qMax(24, button->fontMetrics().height() + 10));
    button->setFixedWidth(qMax(48, button->fontMetrics().horizontalAdvance(button->text()) + 20));
  }
  QRect textArea(const QRect &bounds) const {
    QRect area = page->textColumn().intersected(bounds);
    if (area.width() < 80)
      area = bounds.adjusted(8, 0, -8, 0);
    return area;
  }

protected:
  bool event(QEvent *event) override {
    const bool handled = QFrame::event(event);
    if (event->type() == QEvent::Hide || event->type() == QEvent::Show ||
        event->type() == QEvent::Move || event->type() == QEvent::Resize)
      updateCoverage();
    if (event->type() == QEvent::DevicePixelRatioChange || event->type() == QEvent::ScreenChangeInternal)
      place(false);
    return handled;
  }
  void paintEvent(QPaintEvent *event) override {
    QFrame::paintEvent(event);
    QPainter painter(this);
    painter.setPen(palette().color(QPalette::Mid));
    for (int n : {4, 7, 10})
      painter.drawLine(width() - n, height() - 3, width() - 3, height() - n);
  }
  void mousePressEvent(QMouseEvent *event) override {
    if (event->button() == Qt::LeftButton && (resizing = edgesAt(event->pos()))) {
      dragOrigin = event->globalPosition().toPoint();
      dragSize = size();
      event->accept();
      return;
    }
    QFrame::mousePressEvent(event);
  }
  void mouseMoveEvent(QMouseEvent *event) override {
    if (resizing) {
      resizeTo(event->globalPosition().toPoint());
      return;
    }
    const auto edges = edgesAt(event->pos());
    setCursor(edges == Qt::RightEdge ? Qt::SizeHorCursor :
              edges == Qt::BottomEdge ? Qt::SizeVerCursor :
              edges ? Qt::SizeFDiagCursor : Qt::ArrowCursor);
  }
  void mouseReleaseEvent(QMouseEvent *event) override {
    if (resizing && event->button() == Qt::LeftButton) {
      resizeTo(event->globalPosition().toPoint());
      resizing = {};
      preferences().setValue("dictionary/size", preferred);
      preferences().sync();
      place();
      return;
    }
    QFrame::mouseReleaseEvent(event);
  }
  bool eventFilter(QObject *watched, QEvent *event) override {
    if (watched == upperPanel) {
      const auto type = event->type();
      if (type == QEvent::Show || type == QEvent::Hide || type == QEvent::Move || type == QEvent::Resize)
        place(false);
      return false;
    }
    if (event->type() == QEvent::ShortcutOverride || event->type() == QEvent::KeyPress) {
      auto *key = static_cast<QKeyEvent *>(event);
      if (key->key() == Qt::Key_Escape && key->modifiers() == Qt::NoModifier) {
        event->accept();
        if (event->type() == QEvent::KeyPress && !key->isAutoRepeat() && escapeRequested)
          escapeRequested();
        return true;
      }
    }
    return QFrame::eventFilter(watched, event);
  }

public:
  std::function<void()> closeRequested;
  std::function<void()> escapeRequested;
  template<class Base, Layer Id>
  DictionaryPanel(WritingPage *view, const ReadingEdit *readings, Rendering::OverlayWidget<Base, Id> *upper)
      : OverlayWidget(view->viewport()), page(view), readingEdit(readings), upperPanel(upper) {
    static_assert(Id > Layer::Dictionary);
    hide();
    upper->installEventFilter(this);
    setObjectName("dictionaryPanel");
    setAccessibleName("词典");
    setFocusPolicy(Qt::NoFocus);
    setFrameShape(QFrame::StyledPanel);
    setAutoFillBackground(true);
    setMouseTracking(true);
    setFont(QApplication::font());
    japanese = japaneseFont(font());
    caption->setObjectName("dictionaryCaption");
    QFont captionFont = font();
    captionFont.setWeight(QFont::DemiBold);
    caption->setFont(captionFont);
    headword->setObjectName("dictionaryHeadword");
    headword->setTextInteractionFlags(Qt::TextSelectableByMouse);
    headword->setFocusPolicy(Qt::ClickFocus);
    headword->setMinimumWidth(0);
    headword->setSizePolicy(QSizePolicy::Preferred, QSizePolicy::Preferred);
    reading->setObjectName("dictionaryReading");
    reading->setTextInteractionFlags(Qt::TextSelectableByMouse);
    reading->setFocusPolicy(Qt::ClickFocus);
    reading->setMinimumWidth(0);
    partOfSpeech->setObjectName("dictionaryPos");
    partOfSpeech->setTextInteractionFlags(Qt::TextSelectableByMouse);
    partOfSpeech->setFocusPolicy(Qt::ClickFocus);
    partOfSpeech->setMinimumWidth(0);
    QPalette muted = partOfSpeech->palette();
    muted.setColor(QPalette::WindowText, muted.color(QPalette::Disabled, QPalette::WindowText));
    reading->setPalette(muted);
    partOfSpeech->setPalette(muted);
    styleButton(closeButton);
    closeButton->setObjectName("dictionaryCloseButton");
    closeButton->setToolTip("关闭词典模式");
    body->setObjectName("dictionaryGloss");
    body->setFrameShape(QFrame::NoFrame);
    body->setFocusPolicy(Qt::ClickFocus);
    body->setOpenExternalLinks(false);
    body->setOpenLinks(false);
    body->setTextInteractionFlags(Qt::TextSelectableByMouse | Qt::TextSelectableByKeyboard);
    body->setHorizontalScrollBarPolicy(Qt::ScrollBarAlwaysOff);
    body->setVerticalScrollBarPolicy(Qt::ScrollBarAsNeeded);
    body->setStyleSheet("QTextBrowser { background: transparent; border: none; }");
    body->document()->setDefaultFont(font());
    body->document()->setDocumentMargin(0);
    for (QWidget *selectable : {static_cast<QWidget *>(headword), static_cast<QWidget *>(reading),
                                static_cast<QWidget *>(partOfSpeech), static_cast<QWidget *>(body)})
      selectable->installEventFilter(this);
    box = new QVBoxLayout(this);
    box->setSizeConstraint(QLayout::SetNoConstraint);
    box->setContentsMargins(8, 6, 8, 8);
    box->setSpacing(4);
    headerRow = new QHBoxLayout;
    headerRow->setSpacing(8);
    headerRow->addWidget(caption);
    headerRow->addWidget(headword);
    headerRow->addWidget(reading);
    headerRow->addWidget(partOfSpeech);
    headerRow->addStretch();
    headerRow->addWidget(closeButton);
    box->addLayout(headerRow);
    box->addWidget(body, 1);
    connect(closeButton, &QPushButton::clicked, this, [this] {
      if (closeRequested)
        closeRequested();
    });
    for (auto *bar : {page->verticalScrollBar(), page->horizontalScrollBar()})
      connect(bar, &QScrollBar::valueChanged, this, [this] { place(false); });
    showPlaceholder();
  }
  // Look up the whole word under the edited ruby, not the kana being typed
  // or a selection left behind in the body.
  QTextCursor lookupCursor() const {
    auto cursor = page->textCursor();
    const int pos = readingEdit ? readingEdit->basePosition() : -1;
    if (pos >= 0) {
      cursor.setPosition(pos);
      cursor.movePosition(QTextCursor::NextCharacter);
    }
    return cursor;
  }
  void place(bool reveal = true) {
    if (placing || !mode || !page->document()->isLayoutEnabled())
      return;
    const QRect bounds = page->viewport()->rect();
    if (bounds.width() < 80 || bounds.height() < 60)
      return hide();
    QScopedValueRollback<bool> guard(placing, true);
    const QRect area = textArea(bounds);
    const auto requested = preferred.expandedTo(QSize(240, 84)) * scale();
    const int width = qMin(requested.width(), qMin(area.width(), bounds.width() - 8));
    const int height = qMin(requested.height(), bounds.height() - 8);
    const int x = qBound(bounds.left() + 4, area.left(),
                         qMax(bounds.left() + 4, bounds.right() + 1 - width - 4));
    const auto cursor = lookupCursor();
    QTextCursor last(cursor.block());
    last.movePosition(QTextCursor::EndOfBlock);
    // A block selection deliberately gives the native caret zero width.
    // Its height and baseline are still valid, including on empty final rows.
    const auto line = page->QTextEdit::cursorRect(last);
    if (line.height() <= 0)
      return;
    const auto block = last.block();
    const auto box = page->document()->documentLayout()->blockBoundingRect(block);
    const auto finalLine = block.layout()->lineForTextPosition(last.positionInBlock());
    int y = qMax(line.bottom(), WritingPage::bodyRowRect(last, line).bottom()) + 4;
    if (finalLine.isValid())
      y = qMax(y, qCeil(box.top() + finalLine.y() + finalLine.height()) - page->documentOffset().y() + 4);
    const int maxY = bounds.bottom() + 1 - height - 4;
    const bool reserved = upperPanel && !upperPanel->isHidden();
    if (reveal && !reserved && y > maxY) {
      // Make room below the paragraph without scrolling the lookup offscreen.
      auto *bar = page->verticalScrollBar();
      const int before = bar->value();
      const auto caret = page->cursorRect(cursor);
      const int top = qMin(caret.top(), WritingPage::bodyRowRect(cursor, caret).top());
      const int room = qMax(0, top - bounds.top() - 4);
      bar->setValue(before + qMin(room, y - maxY));
      y -= bar->value() - before;
    }
    // Never clamp upwards over the final line. If the paragraph itself is
    // taller than the viewport, scrolling reveals the panel with its end.
    y = qMax(bounds.top() + 4, y);
    // The formula editor owns scrolling while open. Yield its space without
    // resizing the dictionary or pushing the formula off screen.
    if (reserved && upperPanel->geometry().intersects(QRect(x, y, width, height))) {
      y = upperPanel->geometry().bottom() + 4;
      if (y > maxY)
        return hide();
    }
    const int available = bounds.bottom() + 1 - y - 4;
    if (available < 60)
      return hide();
    setGeometry(x, y, width, qMin(height, available));
    show();
    updateCoverage();
  }
  void setMode(bool on) {
    mode = on;
    if (on)
      place();
    else {
      page->setDictionaryMatch();
      resizing = {};
      hide();
    }
  }
  bool active() const { return mode; }
  void showPlaceholder() {
    page->setDictionaryMatch();
    static const QString placeholder =
        QStringLiteral("将光标移到单词上查看词典释义。");
    if (lastText == QStringLiteral("\x1fplaceholder"))
      return;
    lastText = QStringLiteral("\x1fplaceholder");
    headword->clear();
    reading->clear();
    partOfSpeech->clear();
    headword->hide();
    reading->hide();
    partOfSpeech->hide();
    body->setPlainText(placeholder);
    body->verticalScrollBar()->setValue(0);
  }
  void showEntry(const DictionaryEntry &entry) {
    const QString signature = entry.surface + '\x1f' + entry.headword + '\x1f' + entry.gloss +
                              '\x1f' + entry.reading + '\x1f' + entry.surfaceReading + '\x1f' + entry.pos +
                              QString::number(entry.found) + QString::number(entry.hasGloss);
    if (lastText == signature)
      return;
    lastText = signature;
    setWordFonts(entry.found ? entry.headword : entry.surface);
    if (!entry.found) {
      const bool hasSurface = !entry.surface.isEmpty();
      headword->setText(entry.surface);
      headword->setToolTip(entry.surface);
      reading->setText(entry.reading);
      partOfSpeech->clear();
      headword->setVisible(hasSurface);
      reading->setVisible(hasSurface && !entry.reading.isEmpty());
      partOfSpeech->hide();
      if (hasSurface) {
        body->setPlainText("词库未收录这个词。");
      } else {
        body->setPlainText("将光标移到单词上查看词典释义。");
      }
      body->verticalScrollBar()->setValue(0);
      return;
    }
    headword->setText(entry.deinflected
                          ? entry.surface + QStringLiteral(" → ") + entry.headword
                          : entry.headword);
    headword->setToolTip(headword->text());
    QString sound = entry.surfaceReading.isEmpty() ? entry.reading : entry.surfaceReading;
    if (entry.deinflected && !entry.reading.isEmpty() && sound != entry.reading)
      sound += QStringLiteral(" → ") + entry.reading;
    reading->setText(sound);
    reading->setToolTip(entry.reading);
    partOfSpeech->setText(entry.pos);
    headword->show();
    reading->setVisible(!sound.isEmpty());
    partOfSpeech->setVisible(!entry.pos.isEmpty());
    if (entry.hasGloss && !entry.gloss.isEmpty()) {
      body->setPlainText(entry.gloss);
    } else {
      QString text = QStringLiteral("中文释义未收录。");
      if (!entry.reading.isEmpty())
        text += QStringLiteral("\n读音：") + entry.reading;
      body->setPlainText(text);
    }
    body->verticalScrollBar()->setValue(0);
    body->viewport()->update();
  }
};
