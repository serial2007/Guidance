#include "app/librarysearch.h"
#include "editor/textunits.h"
#include "storage/fulltext.h"
#include "storage/appcache.h"
#include "storage/mdstore.h"
#include <QtConcurrent/QtConcurrentRun>

namespace {
// The GUI thread owns this queue. Chain only writes to the same physical
// notebook. Readers and independent notebooks never wait for these futures.
using IndexResult = QFuture<FullText::Result>;
QHash<QString, IndexResult> &indexWrites() {
  static QHash<QString, IndexResult> jobs;
  return jobs;
}

struct Matches {
  QList<LibrarySearch::Hit> hits;
  int skipped = 0;
  bool truncated = false;
};
constexpr int MaxHits = 1000;
struct SearchAccess {
  bool includeHidden, usePrivateIndex;
  constexpr bool visible(bool hidden) const { return !hidden || includeHidden; }
  constexpr bool readIndex() const { return includeHidden && usePrivateIndex; }
};
static_assert([] {
  for (bool enabled : {false, true})
    for (bool indexed : {false, true}) {
      const SearchAccess access{enabled, indexed};
      if (!access.visible(false) || access.visible(true) != enabled ||
          access.readIndex() != (indexed && access.visible(true))) return false;
    }
  return true;
}(), "A private index cannot grant visibility to a hidden entry");
struct Options {
  QString needle;
  bool variants, matchCase, words, titles, privacy, usePrivate;
};

Matches scan(const QDir &dir, const LibrarySearch::Pages &pages, const Options &o, LibrarySearch::Project project,
             const std::shared_ptr<std::atomic_bool> &stop) {
  Matches out;
  FullText::Matcher matcher;
  matcher.set(o.needle, o.variants, o.matchCase, o.words);
  const SearchAccess access{o.privacy, o.usePrivate};
  FullText::Reader reader(dir, o.needle, o.words, access.readIndex());
  for (const auto &page : pages) {
    if (stop->load() || out.truncated)
      break;
    if (!access.visible(page.hidden))
      continue;
    auto add = [&](const QString &s, int line, int column, const QString &match = {}, int occurrence = 0) {
      if (out.hits.size() == MaxHits) {
        out.truncated = true;
        return;
      }
      const auto preview = s.mid(qMax(0, column - 36), 180).simplified();
      out.hits.append({page.id, page.title, preview, match, line, occurrence});
    };
    const int title = matcher.indexIn(page.title);
    if (title >= 0)
      add(page.title, 0, title);
    if (o.titles || out.truncated)
      continue;
    QString body;
    if (page.draft) {
      body = *page.draft;
    } else {
      QJsonObject row{{"sourcePath", page.id}, {"file", page.file}, {"private", page.hidden}};
      if (!reader.mayContain(row, true))
        continue;
      if (page.implicit)
        row["implicit"] = true;
      QString rich;
      bool bom;
      QByteArray revision;
      if (!MdStore::readContent(dir, row, body, rich, bom, revision)) {
        ++out.skipped;
        continue;
      }
    }
    body.replace("\r\n", "\n").replace('\r', '\n');
    const auto visible = project(body);
    // A Markdown line may be joined to the preceding paragraph, or split
    // into table cells. Count visible occurrences, not document blocks.
    struct Seen {
      SearchPattern pattern;
      qsizetype from = 0;
      int count = 0;
    };
    QHash<QString, Seen> seen;
    int number = 1, scanned = 0, offset = 0;
    for (auto part : QStringView(visible.plain).tokenize(u'\n')) {
      if (stop->load() || out.truncated)
        break;
      const auto line = part.toString();
      int length = 0;
      const int column = matcher.indexIn(line, &length);
      if (column >= 0 && length > 0) {
        const int pos = offset + column;
        const int source = visible.sourceStart.at(pos);
        number += QStringView(body).mid(scanned, source - scanned).count(u'\n');
        scanned = source;
        const auto match = line.mid(column, length);
        auto it = seen.find(match);
        if (it == seen.end()) {
          SearchPattern pattern;
          pattern.set(match, o.variants, o.matchCase);
          it = seen.insert(match, {pattern, 0, 0});
        }
        auto &state = it.value();
        while (state.from <= pos && state.from < visible.plain.size()) {
          int matchedLength = 0;
          const qsizetype found = state.pattern.findIn(visible.plain, state.from, &matchedLength);
          if (found < 0 || found > pos)
            break;
          ++state.count;
          state.from = found + qMax(1, matchedLength);
        }
        add(line, number, column, match, state.count);
      }
      offset += part.size() + 1;
    }
  }
  return out;
}
}

LibrarySearch::LibrarySearch(QMainWindow *parent, Project project) : QWidget(parent), project(project) {
  setObjectName("librarySearch");
  setMinimumWidth(170);
  auto *layout = new QVBoxLayout(this);
  layout->setContentsMargins(0, 0, 0, 0);
  layout->setSpacing(0);
  input->setObjectName("libraryQuery");
  input->setClearButtonEnabled(true);
  input->setPlaceholderText("输入关键词，按回车搜索");
  layout->addWidget(input);
  auto *row = new QHBoxLayout;
  row->setContentsMargins(4, 4, 0, 4);
  row->addWidget(new QLabel("范围"));
  scope->setObjectName("libraryScope");
  scope->setAccessibleName("搜索范围");
  scope->setSizeAdjustPolicy(QComboBox::AdjustToMinimumContentsLengthWithIcon);
  scope->addItems({"整个笔记本", "当前图鉴及子项", "当前词条及子项", "当前文件"});
  row->addWidget(scope, 1);
  layout->addLayout(row);
  connect(scope, &QComboBox::activated, this, &LibrarySearch::chooseScope);
  auto *menu = options;
  auto option = [&](const QString &label, bool checked = false) {
    auto *action = menu->addAction(label);
    action->setCheckable(true);
    action->setChecked(checked);
    connect(action, &QAction::toggled, this, [this] { clearMatches(); });
    return action;
  };
  caseSensitive = option("区分大小写");
  variants = option("简繁通用", true);
  words = option("分词匹配");
  titles = option("仅搜索标题");
  includePrivate = option("搜索私密词条");
  menu->addSeparator();
  indexPrivate = menu->addAction("索引私密词条");
  indexPrivate->setCheckable(true);
  indexPrivate->setObjectName("indexPrivate");
  connect(indexPrivate, &QAction::triggered, this, [this](bool on) {
    // A second window may already be building this book's private shards.
    for (auto *widget : QApplication::allWidgets()) {
      auto *peer = dynamic_cast<LibrarySearch *>(widget);
      if (!peer || peer->book != book)
        continue;
      peer->indexPrivate->setChecked(on);
      if (peer->indexStop)
        *peer->indexStop = true;
      peer->indexStop.reset();
      peer->indexing = false;
      peer->clearMatches();
    }
    if (privateChanged)
      privateChanged(on);
    updateIndex(false, !on);
  });
  menu->addAction("更新全文索引", this, [this] { updateIndex(false); });
  menu->addAction("重建全文索引", this, [this] { updateIndex(true); });
  status->setWordWrap(true);
  status->setTextFormat(Qt::PlainText);
  layout->addWidget(status);
  results->setObjectName("libraryResults");
  results->setFrameShape(QFrame::NoFrame);
  results->setHeaderHidden(true);
  results->setUniformRowHeights(true);
  results->setIndentation(14);
  results->setExpandsOnDoubleClick(false);
  layout->addWidget(results, 1);
  hide();
  connect(input, &QLineEdit::textChanged, this, [this] { clearMatches(); });
  connect(input, &QLineEdit::returnPressed, this, &LibrarySearch::search);
  connect(results, &QTreeWidget::itemClicked, this, &LibrarySearch::activate);
  connect(results, &QTreeWidget::itemActivated, this, &LibrarySearch::activate);
  auto *close = new QShortcut(QKeySequence(Qt::Key_Escape), this);
  close->setContext(Qt::WidgetWithChildrenShortcut);
  connect(close, &QShortcut::activated, this, &QWidget::hide);
}

void LibrarySearch::hideEvent(QHideEvent *event) {
  QWidget::hideEvent(event);
  if (isHidden()) {
    resetResults();
    if (visibilityChanged)
      visibilityChanged();
  }
}

void LibrarySearch::chooseScope(int index) {
  resetResults();
  const auto target = scopeTarget(Scope(index));
  rootId = target.first;
  scope->setToolTip(target.second);
  if (index != Notebook && rootId.isEmpty()) {
    status->setText("请先选择对应的图鉴或词条。");
    return;
  }
  input->setFocus();
  if (!input->text().isEmpty())
    search();
}

LibrarySearch::~LibrarySearch() {
  if (cancelled)
    *cancelled = true;
  if (indexStop)
    *indexStop = true;
}

void LibrarySearch::openBook(const QDir &dir, bool privacy, bool secretIndex) {
  const QDir canonical(dir.canonicalPath().isEmpty() ? dir.absolutePath() : dir.canonicalPath());
  if (book != canonical) {
    if (indexStop)
      *indexStop = true;
    indexStop.reset();
    indexing = false;
    resetResults();
    input->clear();
    rootId.clear();
    scope->setCurrentIndex(Notebook);
    scope->setToolTip({});
  }
  book = canonical;
  includePrivate->setEnabled(privacy);
  if (!privacy)
    includePrivate->setChecked(false);
  indexPrivate->setChecked(secretIndex);
  indexPrivate->setEnabled(privacy || secretIndex);
  const bool opening = isHidden();
  show();
  if (opening && visibilityChanged)
    visibilityChanged();
  input->setFocus();
  input->selectAll();
  clearMatches();
}

void LibrarySearch::resetResults() {
  if (cancelled)
    *cancelled = true;
  catalog.clear();
  results->clear();
  status->clear();
}

void LibrarySearch::invalidate() {
  catalog.clear();
  if (isVisible())
    clearMatches();
}

void LibrarySearch::clearMatches() {
  if (cancelled)
    *cancelled = true;
  results->clear();
  if (!indexing)
    status->clear();
}

void LibrarySearch::search() {
  if (!isVisible() || input->text().isEmpty())
    return;
  if (cancelled)
    *cancelled = true;
  const Options options{input->text(), variants->isChecked(), caseSensitive->isChecked(),
                        words->isChecked(), titles->isChecked(), includePrivate->isChecked(),
                        indexPrivate->isChecked()};
  searchedVariants = options.variants;
  searchedCase = options.matchCase;
  if ((scope->currentIndex() != Notebook && rootId.isEmpty()) ||
      (catalog.isEmpty() && !snapshot(catalog, rootId, scope->currentIndex() == Current))) {
    status->setText("请重新选择搜索范围。");
    return;
  }
  auto stop = cancelled = std::make_shared<std::atomic_bool>(false);
  auto *watch = new QFutureWatcher<Matches>(this);
  connect(watch, &QFutureWatcher<Matches>::finished, this, [this, watch, stop] {
    watch->deleteLater();
    if (*stop)
      return;
    auto result = watch->result();
    results->clear();
    results->setUpdatesEnabled(false);
    QTreeWidgetItem *group = nullptr;
    QString last;
    for (const auto &hit : std::as_const(result.hits)) {
      if (!group || last != hit.id) {
        last = hit.id;
        group = new QTreeWidgetItem(results, {hit.title});
        group->setData(0, Qt::UserRole, hit.id);
        group->setExpanded(true);
      }
      auto *item = new QTreeWidgetItem(group, {hit.line ? QString("%1   %2").arg(hit.line).arg(hit.preview)
                                                        : "标题   " + hit.preview});
      item->setData(0, Qt::UserRole, QVariant::fromValue(hit));
      item->setToolTip(0, hit.preview.toHtmlEscaped());
    }
    results->setUpdatesEnabled(true);
    auto label = QString("%1 个文件，%2 行匹配").arg(results->topLevelItemCount()).arg(result.hits.size());
    if (result.truncated)
      label += "（仅显示前 1000 条）";
    if (result.skipped)
      label += QString("，跳过 %1 个文件").arg(result.skipped);
    status->setText(label);
  });
  status->setText("正在搜索…");
  watch->setFuture(QtConcurrent::run(scan, book, catalog, options, project, stop));
}

QTextCursor LibrarySearch::locate(const Hit &hit, QTextDocument *document, bool source) const {
  if (hit.match.isEmpty() || hit.occurrence <= 0)
    return {};
  SearchPattern pattern;
  pattern.set(hit.match, searchedVariants, searchedCase);
  if (!source) {
    QTextCursor found;
    int from = 0;
    for (int n = 0; n < hit.occurrence; ++n) {
      found = pattern.find(document, from);
      if (found.isNull())
        return {};
      from = found.selectionEnd();
    }
    return found;
  }
  const auto text = EditHistory::captureUnits(document);
  // The source editor may have reformatted tables or hidden HTML since
  // the snapshot. Map its current text rather than using stale columns.
  const auto map = project(text);
  qsizetype pos = -1;
  int length = 0;
  qsizetype from = 0;
  for (int n = 0; n < hit.occurrence; ++n) {
    pos = pattern.findIn(map.plain, from, &length);
    if (pos < 0 || length <= 0)
      return {};
    from = pos + length;
  }
  const int last = int(pos) + length - 1;
  if (last >= map.sourceStart.size())
    return {};
  QTextCursor cursor(document);
  cursor.setPosition(map.sourceStart.at(int(pos)));
  cursor.setPosition(map.sourceStart.at(last) + 1, QTextCursor::KeepAnchor);
  return cursor;
}

void LibrarySearch::activate(QTreeWidgetItem *item) {
  if (item && item->parent() && navigate)
    navigate(item->data(0, Qt::UserRole).value<Hit>());
}

void LibrarySearch::updateIndex(bool rebuild, bool purge) {
  if (indexing && !purge)
    return;
  // Index updates must always see the entire notebook, even after a scoped query.
  Pages pages;
  if (!purge && !snapshot(pages, {}, false))
    return;
  auto stop = indexStop = std::make_shared<std::atomic_bool>(false);
  indexing = true;
  status->setText(purge ? "正在清除私密索引…" : "正在更新全文索引…");
  const auto key = AppCache::pathId(book.absolutePath());
  auto *watch = new QFutureWatcher<FullText::Result>(qApp);
  connect(watch, &QFutureWatcher<FullText::Result>::finished, watch, [watch, key] {
    if (indexWrites().value(key).isFinished())
      indexWrites().remove(key);
    watch->deleteLater();
  });
  connect(watch, &QFutureWatcher<FullText::Result>::finished, this, [this, watch, dir = book, purge, stop] {
    if (dir != book || indexStop != stop)
      return;
    indexing = false;
    const auto r = watch->result();
    if (!r.ready || input->text().isEmpty())
      status->setText(!r.ready ? r.error : purge ? "私密索引已清除" :
                      QString("已索引 %1 个文件，更新 %2 个").arg(r.indexed).arg(r.updated));
  });
  auto job = [pages = std::move(pages), dir = book, secret = indexPrivate->isChecked(), rebuild, purge, stop] {
    FullText::Result r;
    if (purge) {
      r.ready = FullText::clearPrivate(dir, r.error);
      return r;
    }
    QJsonArray rows;
    for (const auto &page : pages) {
      if (*stop)
        return r;
      if (!page.file.isEmpty() && !page.implicit)
        rows.append(QJsonObject{{"sourcePath",page.id},{"file",page.file},{"private",page.hidden}});
    }
    return FullText::lookup(dir, rows, {}, {}, false, rebuild, secret, stop.get());
  };
  auto &jobs = indexWrites();
  auto future = jobs.contains(key)
      ? jobs[key].then(QtFuture::Launch::Async, [job = std::move(job)](const FullText::Result &) { return job(); })
      : QtConcurrent::run(std::move(job));
  jobs.insert(key, future);
  watch->setFuture(future);
}
