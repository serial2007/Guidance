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

  void paragraph(QTextCursor &cursor, const QTextBlock &source, bool fresh,
                 const Logical::Span *cut=nullptr,bool merge=false) {
    auto format = source.blockFormat();
    format.setObjectIndex(-1);
    if (cut && !cut->empty() && cut->first>source.position() &&
        !verbatim(source) && !source.textList()) format=QTextBlockFormat();
    auto initial = source.charFormat();
    if (fresh && !merge) {
      cursor.setBlockFormat(format);
      // A frame or cell already owns the preceding separator. Its text
      // style still belongs to the source paragraph, including an empty one.
      const auto separator = cursor.blockCharFormat();
      initial.setObjectIndex(separator.objectIndex());
      if (initial != separator)
        cursor.setBlockCharFormat(initial);
    } else if (!fresh) {
      cursor.insertBlock(format, initial);
    }
    if (const auto *group = source.textList()) {
      auto *&list = lists[group];
      if (!list) {
        auto f=group->format();
#if QT_VERSION >= QT_VERSION_CHECK(6, 6, 0)
        if (cut) {
          const auto start=qint64(ListMarkers::start(f))+qMax(0,ListMarkers::rank(group,source));
          if (start<=(std::numeric_limits<int>::max)()) f.setStart(int(start));
        }
#endif
        list=cursor.createList(f);
      } else
        list->add(cursor.block());
    }
    for (auto i = source.begin(); !i.atEnd(); ++i) {
      const auto run = i.fragment();
      const Logical::Span extent{run.position(),run.position()+run.length()};
      const auto kept=cut ? extent.intersect(*cut) : extent;
      if (kept.empty()) continue;
      const auto units=kept.length();
      const auto style = run.charFormat();
      const auto *frame = style.isImageFormat() && style.objectIndex() >= 0
          ? qobject_cast<const QTextFrame *>(source.document()->objectForFormat(style)) : nullptr;
      if (frame) {
        auto image = style.toImageFormat();
        image.setObjectIndex(-1);
        // A format run can own multiple occurrences. Freeze the same
        // clipped extent as the text path and rebuild every floating
        // frame in the destination's object namespace.
        const auto placement=frame->frameFormat();
        for (int at=0;at<units;++at) {
          cursor.insertImage(image,placement.position());
          auto end=cursor.block().end();
          const auto inserted=(--end).fragment().charFormat();
          auto *local=qobject_cast<QTextFrame *>(cursor.document()->objectForFormat(inserted));
          if (local) local->setFrameFormat(placement);
        }
      } else {
        cursor.insertText(run.text().mid(kept.first-run.position(),units), style);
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

  QTextCursor contents(QTextCursor cursor, QTextFrame::iterator it, QTextFrame::iterator end,
                       bool mergeFirst=false) {
    // A new document, each cell and the end of each inserted frame already
    // supply an empty paragraph. Only consecutive paragraphs need a split.
    bool fresh = true;
    for (; it != end; ++it) {
      const auto *frame = it.currentFrame();
      if (!frame) {
        paragraph(cursor,it.currentBlock(),fresh,nullptr,mergeFirst);
        mergeFirst=false;
        fresh = false;
        continue;
      }
      mergeFirst=false;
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
    return cursor;
  }

public:
  // The same logical walk supplies plain text and rich channels. A
  // rectangular selection is never enlarged to its linear bounding box.
  void selection(QTextCursor target,const Logical::Selection &selection) {
    const auto cut=selection.endpoints().ordered();
    const QTextTable *input=nullptr;
    QTextTable *output=nullptr;
    bool fresh=true, separator=false;
    selection.visit([&](const QTextBlock &b,Logical::BlockSlice slice) {
      const auto *table=QTextCursor(b).currentTable();
      if (table && (selection.rectangular() ||
                    (cut.first<table->firstPosition() && cut.end>table->lastPosition()))) {
        const auto rows=selection.rectangular() ? selection.selectedRows() : Logical::Span{0,table->rows()};
        const auto cols=selection.rectangular() ? selection.selectedColumns() : Logical::Span{0,table->columns()};
        const auto cell=table->cellAt(b.position());
        if (!cell.isValid() || !rows.contains(cell.row()) || !cols.contains(cell.column())) return;
        if (input!=table) {
          input=table;
          auto format=table->format();
          if (cols.length()!=table->columns()) {
            const auto widths=format.columnWidthConstraints();
            if (widths.size()==table->columns())
              format.setColumnWidthConstraints(widths.mid(cols.first,cols.length()));
          }
          output=target.insertTable(rows.length(),cols.length(),format);
          output->setProperty("guidanceParagraphBefore",table->property("guidanceParagraphBefore"));
        }
        const int r=cell.row()-rows.first,c=cell.column()-cols.first;
        const bool initial=b==cell.firstCursorPosition().block();
        if (initial && ScopeKernel::spanning(cell.rowSpan(),cell.columnSpan()))
          output->mergeCells(r,c,qMin(cell.rowSpan(),rows.end-cell.row()),
                                 qMin(cell.columnSpan(),cols.end-cell.column()));
        auto dest=output->cellAt(r,c);
        if (initial) {
          auto style=cell.format();
          style.clearProperty(QTextFormat::TableCellRowSpan);
          style.clearProperty(QTextFormat::TableCellColumnSpan);
          dest.setFormat(style);
        }
        auto write=dest.lastCursorPosition();
        paragraph(write,b,initial,&slice.text);
        target.setPosition(output->lastPosition()+1);
        fresh=true;
        separator=false;
        return;
      }
      paragraph(target,b,fresh,&slice.text);
      fresh=false;
      separator=slice.separator;
    });
    if (separator) target.insertBlock(QTextBlockFormat(),QTextCharFormat());
  }
  QTextCursor install(QTextCursor cursor,const QTextDocument &source,bool mergeFirst) {
    const auto *root=source.rootFrame();
    return contents(cursor,root->begin(),root->end(),mergeFirst);
  }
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

void copySelection(QTextCursor target,const Logical::Selection &selection) {
  DocumentCopy(false).selection(target,selection);
}

QTextCursor installContents(QTextCursor cursor,const QTextDocument &source,bool mergeFirst) {
  return DocumentCopy(false).install(cursor,source,mergeFirst);
}

std::unique_ptr<QTextDocument> cloneDocument(const QTextDocument *source, bool layout) {
  return DocumentCopy(true).copy(source, layout);
}

std::unique_ptr<QTextDocument> snapshotDocument(const QTextDocument *source) {
  return DocumentCopy(false).copy(source, false);
}
} // namespace Markdown
