#include "document/markdown.h"
#include "document/render.h"

namespace Markdown {
namespace {
// An object's index belongs to exactly one QTextDocument. Recreate each
// list once, even when a nested list separates two of its paragraphs.
class DocumentCopy final {
  QHash<const QTextList *, QTextList *> lists;
  QSet<QUrl> images;
  const bool includeImages;

  void paragraph(QTextCursor &cursor, const QTextBlock &source, bool fresh) {
    auto format = source.blockFormat();
    format.setObjectIndex(-1);
    auto initial = source.charFormat();
    if (fresh) {
      cursor.setBlockFormat(format);
      // A frame or cell already owns the preceding separator. Its text
      // style still belongs to the source paragraph, including an empty one.
      const auto separator = cursor.blockCharFormat();
      initial.setObjectIndex(separator.objectIndex());
      if (initial != separator)
        cursor.setBlockCharFormat(initial);
    } else {
      cursor.insertBlock(format, initial);
    }
    if (const auto *group = source.textList()) {
      auto *&list = lists[group];
      if (!list)
        list = cursor.createList(group->format());
      else
        list->add(cursor.block());
    }
    for (auto i = source.begin(); !i.atEnd(); ++i) {
      const auto run = i.fragment();
      const auto style = run.charFormat();
      const auto *frame = style.isImageFormat() && style.objectIndex() >= 0
          ? qobject_cast<const QTextFrame *>(source.document()->objectForFormat(style)) : nullptr;
      if (frame) {
        auto image = style.toImageFormat();
        image.setObjectIndex(-1);
        cursor.insertImage(image, frame->frameFormat().position());
        // The insertion style omits object indices. Read the image itself.
        auto end = cursor.block().end();
        const auto inserted = (--end).fragment().charFormat();
        auto *local = qobject_cast<QTextFrame *>(cursor.document()->objectForFormat(inserted));
        if (local) local->setFrameFormat(frame->frameFormat());
      } else {
        cursor.insertText(run.text(), style);
      }
      if (includeImages && style.isImageFormat()) {
        const auto *doc = source.document();
        const QUrl name(style.toImageFormat().name());
        const auto key = doc->baseUrl().resolved(name);
        if (name.isEmpty() || images.contains(key)) continue;
        images.insert(key);
        // Reading a disk URL via the live document would retain every
        // exported picture on screen. Give the output its own full image.
        const auto file = Rendering::Render::Images::localFile(doc->baseUrl(), name);
        const auto image = file.isEmpty() ? doc->resource(QTextDocument::ImageResource, name)
                                          : QVariant::fromValue(QImage(file));
        if (image.isValid())
          cursor.document()->addResource(QTextDocument::ImageResource, key, image);
      }
    }
  }

  QTextTable *grid(QTextCursor &cursor, const QTextTable *source) {
    auto *table = cursor.insertTable(source->rows(), source->columns(), source->format());
    table->setProperty("guidanceParagraphBefore", source->property("guidanceParagraphBefore"));
    for (int r = 0; r < source->rows(); ++r) {
      for (int col = 0; col < source->columns(); ++col) {
        const auto cell = source->cellAt(r, col);
        if (cell.row() != r || cell.column() != col) continue;
        // Rebuild ownership before copying the anchor. A format alone
        // cannot remove the extra cell boundaries from the undo mirror.
        if (ScopeKernel::spanning(cell.rowSpan(),cell.columnSpan()))
          table->mergeCells(r,col,cell.rowSpan(),cell.columnSpan());
        auto target = table->cellAt(r, col);
        auto style=cell.format();
        style.clearProperty(QTextFormat::TableCellRowSpan);
        style.clearProperty(QTextFormat::TableCellColumnSpan);
        target.setFormat(style);
        contents(target.firstCursorPosition(), cell.begin(), cell.end());
      }
    }
    return table;
  }

  void contents(QTextCursor cursor, QTextFrame::iterator it, QTextFrame::iterator end) {
    // A new document, each cell and the end of each inserted frame already
    // supply an empty paragraph. Only consecutive paragraphs need a split.
    bool fresh = true;
    for (; it != end; ++it) {
      const auto *frame = it.currentFrame();
      if (!frame) {
        paragraph(cursor, it.currentBlock(), fresh);
        fresh = false;
        continue;
      }
      QTextFrame *target;
      if (const auto *table = qobject_cast<const QTextTable *>(frame))
        target = grid(cursor, table);
      else {
        target = cursor.insertFrame(frame->frameFormat());
        contents(target->firstCursorPosition(), frame->begin(), frame->end());
      }
      cursor.setPosition(target->lastPosition()+1);
      fresh = true;
    }
  }

public:
  explicit DocumentCopy(bool resources) : includeImages(resources) {}
  std::unique_ptr<QTextDocument> copy(const QTextDocument *source, bool layout) {
    if (LayoutTrace::current) ++LayoutTrace::current->clones;
    auto result = std::make_unique<QTextDocument>();
    result->setLayoutEnabled(false);
    result->setUndoRedoEnabled(false);
    result->setDefaultFont(source->defaultFont());
    result->setDefaultStyleSheet(source->defaultStyleSheet());
    result->setDefaultTextOption(source->defaultTextOption());
    result->setDefaultCursorMoveStyle(source->defaultCursorMoveStyle());
    result->setBaseUrl(source->baseUrl());
    result->setResourceProvider(source->resourceProvider());
    result->setPageSize(source->pageSize());
    result->setDocumentMargin(source->documentMargin());
    result->setIndentWidth(source->indentWidth());
    result->setBaselineOffset(source->baselineOffset());
    result->setSubScriptBaseline(source->subScriptBaseline());
    result->setSuperScriptBaseline(source->superScriptBaseline());
    for (const auto key : {QTextDocument::DocumentTitle, QTextDocument::DocumentUrl, QTextDocument::CssMedia})
      result->setMetaInformation(key, source->metaInformation(key));
#if QT_VERSION >= QT_VERSION_CHECK(6, 8, 0)
    result->setMetaInformation(QTextDocument::FrontMatter, source->metaInformation(QTextDocument::FrontMatter));
#endif
    for (const auto name : {"guidanceZoomFactor", "guidanceBasePoints"})
      result->setProperty(name, source->property(name));
    const auto *root = source->rootFrame();
    result->rootFrame()->setFrameFormat(root->frameFormat());
    QTextCursor out(result.get());
    out.beginEditBlock();
    contents(out, root->begin(), root->end());
    out.endEditBlock();
    Q_ASSERT(result->blockCount() == source->blockCount() && result->characterCount() == source->characterCount());
    result->setModified(source->isModified());
    result->setLayoutEnabled(layout);
    return result;
  }
};
} // namespace

std::unique_ptr<QTextDocument> cloneDocument(const QTextDocument *source, bool layout) {
  return DocumentCopy(true).copy(source, layout);
}

std::unique_ptr<QTextDocument> snapshotDocument(const QTextDocument *source) {
  return DocumentCopy(false).copy(source, false);
}
} // namespace Markdown
