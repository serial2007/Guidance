#pragma once
#include <QTextBlock>
#include <QTextDocument>
#include <QTextCursor>
#include <QTextFormat>
#include <QTextLayout>
#include <QTransform>
#include <QtMath>

namespace Ruby {
// The base stays in the text stream. Group distinguishes adjacent words
// with the same reading even when Qt merges their other character formats.
constexpr int Reading = QTextFormat::UserProperty + 140;
constexpr int Style = QTextFormat::UserProperty + 141;
constexpr int Group = QTextFormat::UserProperty + 142;
constexpr int Padding = QTextFormat::UserProperty + 144;
constexpr int Rows = QTextFormat::UserProperty + 145;
// Session-only. Manual changes and all portable representations omit it.
constexpr int Generated = QTextFormat::UserProperty + 146;

struct Row {
  int top = 0;
  int height = 0;
  int baseline = 0;
  QHash<quint64, int> readingOffsets;
  bool operator==(const Row &other) const {
    return top == other.top && height == other.height && baseline == other.baseline &&
           readingOffsets == other.readingOffsets;
  }
};
inline QList<Row> rows(const QTextBlockFormat &f) {
  return f.property(Rows).value<QList<Row>>();
}

struct Annotation {
  QString text;
  QString style;
};
QList<Annotation> prepare(QString &source, const QString &marker);
void restore(QTextDocument *doc, const QString &marker, const QList<Annotation> &annotations);
// Group identifiers are local to a document. Across two documents
// compare the positions at which annotations start, never the counters.
bool continuesReading(const QTextCharFormat &first,const QTextCharFormat &next);
bool startsReading(QTextBlock::iterator it,int offset,int at);
void clear(QTextCharFormat &format);
void apply(QTextCursor &range, const Annotation &note, bool generated = false);
QRectF bounds(const QTextCursor &range, QPointF near = {});
QList<QTextCursor> ranges(const QTextCursor &selection);
QString markup(QTextBlock::iterator &it, bool heading, bool pure, QStringList *outerCss = nullptr);
QString toHtml(const QTextDocument *doc, bool fragment = false);
// Canonical baseline on a raster canvas shared by the page and its
// one-line editor. The same half-pixel can arrive through different
// translations. Choose the final physical row only once. Leave x fractional.
inline QPointF paintTop(const QTransform &device, QPointF top, qreal ascent) {
  if (device.type() > QTransform::TxScale || !device.isInvertible()) return top;
  const auto y = device.map(top + QPointF(0, ascent)).y();
  if (!qIsFinite(y)) return top;
  const qreal half = std::floor(y) + .5;
  const auto pixel = qRound64(qFuzzyCompare(y, half) ? half : y);
  top.ry() += (pixel - y) / device.m22();
  return top;
}
struct ReadingFace {
  QFont font;
  QString displayName;
  bool inherited = true;
  QList<QTextLayout::FormatRange> runs;
};
struct DraftGeometry {
  qreal ascent = 0;
  QRectF ink;
};
DraftGeometry draftGeometry(const ReadingFace &face, const QString &text, QPaintDevice *device);
ReadingFace readingFace(const QTextCharFormat &format, const QTextDocument *doc);
inline QFont readingFont(const QTextCharFormat &format, const QTextDocument *doc) {
  return readingFace(format, doc).font;
}
void arrange(QTextDocument *doc, QTextBlock first, QTextBlock stop);
QTextCursor hitTest(QTextDocument *doc, const QPointF &point);
bool change(const QTextCursor &range, const Annotation &note);
void preview(QTextDocument *doc, const QTextCharFormat &format = {});
QColor ink(const QTextCharFormat &format);
QColor background(const QTextCharFormat &format);
bool space(const QTextBlock &block);
void draw(QPainter &painter, QTextDocument *doc, const QRectF &clip, int first = -1, int stop = -1);
} // namespace Ruby
