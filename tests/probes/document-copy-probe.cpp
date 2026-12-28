#include "document/markdown.h"

namespace document_copy_probe {
static void check(bool ok, const char *reason) {
  if (!ok) qFatal("document copy: %s", reason);
}

static QTextFormat logical(QTextFormat format) {
  format.setObjectIndex(-1);
  return format;
}

static void compare(const QTextDocument &doc, const QTextDocument &copy) {
  check(copy.toRawText() == doc.toRawText(), "raw UTF-16 and frame boundaries");
  check(copy.blockCount() == doc.blockCount(), "paragraph count");
  QHash<const QTextList *, const QTextList *> groups;
  auto b = copy.begin();
  for (auto a = doc.begin(); a.isValid(); a = a.next(), b = b.next()) {
    check(a.position() == b.position() && a.length() == b.length(), "paragraph range");
    check(logical(a.blockFormat()) == logical(b.blockFormat()), "paragraph format");
    check(logical(a.charFormat()) == logical(b.charFormat()), "separator or cell format");
    if (const auto *list = a.textList()) {
      auto *peer = b.textList();
      check(peer && list != peer && list->format() == peer->format() &&
            list->count() == peer->count(), "independent list");
      check(groups.value(list, peer) == peer, "nested siblings share one list");
      groups.insert(list, peer);
    } else {
      check(!b.textList(), "unexpected list");
    }
    auto right = b.begin();
    for (auto left = a.begin(); !left.atEnd(); ++left, ++right) {
      check(!right.atEnd() && left.fragment().text() == right.fragment().text() &&
            logical(left.fragment().charFormat()) == logical(right.fragment().charFormat()), "inline text and style");
    }
    check(right.atEnd(), "unexpected inline text");
  }
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTextDocument doc;
  doc.setLayoutEnabled(false);
  doc.setBaseUrl(QUrl("memory:/notes/"));
  doc.setProperty("guidanceZoomFactor", 1.5);
  doc.setProperty("guidanceBasePoints", 11.);
  doc.setDocumentMargin(7.5);
  doc.setIndentWidth(21.);
  doc.setBaselineOffset(2.);
  doc.setDefaultStyleSheet("p {color:red}");
  doc.setMetaInformation(QTextDocument::DocumentTitle, "测试");
  doc.setPageSize({650, 800});
  doc.setUseDesignMetrics(true);
  auto option = doc.defaultTextOption();
  option.setTabStopDistance(175.);
  doc.setDefaultTextOption(option);
  QTextCursor c(&doc);
  QTextBlockFormat first;
  first.setHeadingLevel(3);
  first.setTopMargin(17);
  first.setProperty(QTextFormat::UserProperty + 1234, QStringLiteral("extension"));
  QTextCharFormat color;
  color.setForeground(Qt::darkGreen);
  c.setBlockFormat(first);
  c.setBlockCharFormat(color);
  compare(doc, *Markdown::snapshotDocument(&doc));
  first.setProperty(QTextFormat::BlockTrailingHorizontalRulerWidth,
                    QVariant::fromValue(QTextLength(QTextLength::PercentageLength, 100)));
  c.setBlockFormat(first);
  compare(doc, *Markdown::snapshotDocument(&doc));
  first = {};
  first.setMarker(QTextBlockFormat::MarkerType::Checked);
  c.setBlockFormat(first);
  auto *outer = c.createList(QTextListFormat::ListDecimal);
  c.insertBlock({}, {});
  c.createList(QTextListFormat::ListDisc);
  c.insertText("内层", color);
  c.insertBlock({}, {});
  outer->add(c.block());
  c.insertText("末项");
  c.insertBlock({}, {});
  auto *table = c.insertTable(3, 3);
  table->setProperty("guidanceParagraphBefore", true);
  table->cellAt(1,0).firstCursorPosition().insertText("independent");
  table->cellAt(0,2).firstCursorPosition().insertText("separate");
  auto cell = table->cellAt(0, 0);
  auto style = cell.format().toTableCellFormat();
  style.setBackground(Qt::yellow);
  style.setTopPadding(8.25);
  cell.setFormat(style);
  auto inner = cell.firstCursorPosition();
  inner.insertText("a", color);
  inner.insertBlock();
  inner.insertText("b");
  inner.insertImage("cached");
  inner.insertImage("provisioned");
  table->cellAt(2, 2).firstCursorPosition().insertText("尾");
  c.setPosition(table->lastPosition()+1);
  c.mergeBlockCharFormat(color);
  c.insertText("after");
  QTextImageFormat floating;
  floating.setName("provisioned");
  c.insertImage(floating, QTextFrameFormat::FloatRight);
  auto tail = doc.lastBlock().end();
  auto *frame = qobject_cast<QTextFrame *>(doc.objectForFormat((--tail).fragment().charFormat()));
  check(frame, "floating image fixture");
  auto border = frame->frameFormat();
  border.setBorder(2.5);
  frame->setFrameFormat(border);
  const auto cached = doc.baseUrl().resolved(QUrl("cached"));
  QImage image(3, 4, QImage::Format_ARGB32);
  image.fill(Qt::darkGreen);
  doc.addResource(QTextDocument::ImageResource, cached, image);
  int requests = 0;
  doc.setResourceProvider([&](const QUrl &) { ++requests; return image; });
  const auto history = Markdown::snapshotDocument(&doc);
  check(!requests && !history->isLayoutEnabled() && !history->isUndoRedoEnabled(), "lazy history");
  compare(doc, *history);
  const auto copy = Markdown::cloneDocument(&doc);
  compare(doc, *copy);
  check(copy->baseUrl() == doc.baseUrl() && copy->pageSize() == doc.pageSize() &&
        copy->documentMargin() == doc.documentMargin() && copy->indentWidth() == doc.indentWidth() &&
        copy->useDesignMetrics() && copy->defaultTextOption().tabStopDistance() == 175. &&
        copy->baselineOffset() == doc.baselineOffset() && copy->defaultStyleSheet() == doc.defaultStyleSheet() &&
        copy->metaInformation(QTextDocument::DocumentTitle) == doc.metaInformation(QTextDocument::DocumentTitle) &&
        copy->property("guidanceZoomFactor") == doc.property("guidanceZoomFactor") &&
        copy->property("guidanceBasePoints") == doc.property("guidanceBasePoints"), "document settings");
  const auto grids = Markdown::tables(copy.get());
  check(grids.size() == 1 && grids.first() != table && grids.first()->format() == table->format() &&
        grids.first()->property("guidanceParagraphBefore").toBool() &&
        grids.first()->cellAt(1,0).rowSpan() == 1 && grids.first()->cellAt(0,2).columnSpan() == 1,
        "independent table cells");
  auto end = copy->lastBlock().end();
  const auto *local = qobject_cast<QTextFrame *>(copy->objectForFormat((--end).fragment().charFormat()));
  check(local && local != frame && local->frameFormat() == border, "independent floating image frame");
  copy->setResourceProvider({});
  for (const auto &path : {"cached", "provisioned"})
    check(copy->resource(QTextDocument::ImageResource, QUrl(path)).value<QImage>() == image, "image resource");
  check(requests == 1, "one request per referenced resource");
  QTextCursor(copy.get()).insertText("x");
  check(doc.begin().text().isEmpty(), "independent edit");
  return 0;
}
} // namespace document_copy_probe
