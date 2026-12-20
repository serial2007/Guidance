#include "editor/grammarcheck.h"
#ifndef Q_MOC_RUN
#include "document/markdown.h"
#include "storage/appcache.h"
#endif
#include <QHash>
#include <QElapsedTimer>
#include <QFutureWatcher>
#include <QProcess>
#include <QtConcurrent/QtConcurrentRun>
#include <QCoreApplication>
#include <QFileInfo>
#include <QJsonArray>
#include <QJsonDocument>
#include <QJsonObject>
#include <QMenu>
#include <QActionGroup>
#include <QStandardPaths>
#include <QTextBoundaryFinder>
#include <unicode/locid.h>
#include <algorithm>
#include <atomic>

namespace GrammarCheck {
static const auto rulesKey = QStringLiteral("grammar/disabledRules");

QList<Issue> Exclusions::filter(const QList<Issue> &issues) {
  const auto disabled = settings.value(rulesKey).toMap();
  if (disabled.isEmpty() && local.isEmpty())
    return issues;
  // A cursor follows edits before the ignored word. Editing the word itself
  // expires the exception. Never put document text in the global settings.
  local.removeIf([](const Local &item) {
    return !item.range.isNull() && item.range.selectedText() != item.text;
  });
  QSet<QPair<QString, QString>> all;
  QHash<int, QPair<QString, QString>> once;
  for (const auto &item : std::as_const(local)) {
    const auto key = qMakePair(item.rule, item.text);
    if (item.range.isNull())
      all.insert(key);
    else
      once.insert(item.range.selectionStart(), key);
  }
  QList<Issue> visible;
  for (const auto &issue : issues) {
    if (!issue.rules.isEmpty() && std::all_of(issue.rules.keyBegin(), issue.rules.keyEnd(),
                                              [&](const QString &key) { return disabled.contains(key); }))
      continue;
    if (!local.isEmpty()) {
      const auto key = qMakePair(issue.rules.isEmpty() ? issue.message : issue.rules.firstKey(), issue.text);
      if (all.contains(key) || once.value(issue.start) == key)
        continue;
    }
    visible.append(issue);
  }
  return visible;
}

void Exclusions::addActions(QMenu &menu, QTextEdit *page, const Issue &issue) {
  const auto rule = issue.rules.isEmpty() ? issue.message : issue.rules.firstKey();
  QTextCursor range(page->document());
  range.setPosition(issue.start);
  range.setPosition(issue.end, QTextCursor::KeepAnchor);
  for (const auto &replacement : issue.suggestions) {
    const auto label = replacement.isEmpty() ? QString("删除“%1”").arg(issue.text) : replacement;
    auto *suggestion = menu.addAction(QString(label).replace("&", "&&"), &menu,
        [page, range, replacement, text = issue.text]() mutable {
      if (page->isReadOnly() || range.isNull() || range.document() != page->document() || range.selectedText() != text)
        return;
      range.beginEditBlock();
      if (replacement.isEmpty())
        range.removeSelectedText();
      else
        range.insertText(replacement);
      range.endEditBlock();
      page->setTextCursor(range);
      page->setFocus();
    });
    auto font = menu.font();
    font.setBold(true);
    suggestion->setFont(font);
    suggestion->setEnabled(!page->isReadOnly());
    suggestion->setToolTip(issue.message);
  }
  if (issue.suggestions.isEmpty())
    menu.addAction("无修改建议")->setEnabled(false);
  menu.addSeparator();
  menu.addAction("忽略此处", &menu, [this, range, rule, text = issue.text] {
    if (range.isNull() || range.selectedText() != text)
      return;
    local.append(Local{text, rule, range});
    changed();
  });
  menu.addAction("全部忽略", &menu, [this, rule, text = issue.text] {
    local.append(Local{text, rule, {}});
    changed();
  })->setToolTip("在本文中忽略全部相同错误");
  if (!issue.rules.isEmpty()) {
    auto *action = menu.addAction(issue.rules.size() == 1 ? QStringLiteral("屏蔽此规则") :
                                  QString("屏蔽此处的 %1 条规则").arg(issue.rules.size()),
                                  &menu, [this, rules = issue.rules] {
      auto disabled = settings.value(rulesKey).toMap();
      for (auto it = rules.cbegin(); it != rules.cend(); ++it)
        disabled.insert(it.key(), it.value());
      settings.setValue(rulesKey, disabled);
      settings.sync();
      changed();
    });
    action->setToolTip("对所有文档生效：\n" + issue.rules.keys().join('\n'));
    menu.setToolTipsVisible(true);
  }
  menu.addSeparator();
}

void Exclusions::manage(QWidget *parent) {
  QDialog dialog(parent);
  dialog.setWindowTitle("管理语法屏蔽");
  dialog.resize(620, 350);
  auto *layout = new QVBoxLayout(&dialog);
  auto *tree = new QTreeWidget;
  tree->setHeaderLabels({"范围", "内容或规则", "说明"});
  tree->setRootIsDecorated(false);
  tree->setSelectionMode(QAbstractItemView::ExtendedSelection);
  tree->setColumnWidth(1, 230);
  layout->addWidget(tree);
  auto *buttons = new QDialogButtonBox(QDialogButtonBox::Close);
  auto *restore = buttons->addButton("恢复所选", QDialogButtonBox::ActionRole);
  auto *reset = buttons->addButton("全部恢复", QDialogButtonBox::ActionRole);
  layout->addWidget(buttons);
  auto reload = [&] {
    tree->clear();
    for (int i = 0; i < local.size(); ++i) {
      const auto &item = local.at(i);
      const auto scope = item.range.isNull() ? QStringLiteral("本文全部") :
          QString("本文第 %1 段").arg(item.range.blockNumber() + 1);
      auto *row = new QTreeWidgetItem(tree, {scope, item.text, item.rule});
      row->setData(0, Qt::UserRole, i);
    }
    const auto disabled = settings.value(rulesKey).toMap();
    for (auto it = disabled.cbegin(); it != disabled.cend(); ++it) {
      auto *row = new QTreeWidgetItem(tree, {"所有文档", it.key(), it.value().toString()});
      row->setToolTip(1, it.key());
      row->setToolTip(2, it.value().toString());
    }
    reset->setEnabled(tree->topLevelItemCount() > 0);
    restore->setEnabled(false);
  };
  reload();
  QObject::connect(tree, &QTreeWidget::itemSelectionChanged, &dialog, [=] {
    restore->setEnabled(!tree->selectedItems().isEmpty());
  });
  QObject::connect(restore, &QPushButton::clicked, &dialog, [&] {
    auto disabled = settings.value(rulesKey).toMap();
    for (int i = tree->topLevelItemCount() - 1; i >= 0; --i) {
      const auto *row = tree->topLevelItem(i);
      if (!row->isSelected())
        continue;
      const auto index = row->data(0, Qt::UserRole);
      if (index.isValid()) {
        if (index.toInt() < local.size())
          local.removeAt(index.toInt());
      } else {
        disabled.remove(row->text(1));
      }
    }
    settings.setValue(rulesKey, disabled);
    settings.sync();
    changed();
    reload();
  });
  QObject::connect(reset, &QPushButton::clicked, &dialog, [=] {
    tree->selectAll();
    restore->click();
  });
  QObject::connect(buttons, &QDialogButtonBox::rejected, &dialog, &QDialog::reject);
  dialog.exec();
}

QStringList command() {
  const auto cli = QStandardPaths::findExecutable("languagetool");
  if (!cli.isEmpty())
    return {cli};
  // Upstream portable distributions supply a command-line jar.
  QStringList homes{qEnvironmentVariable("LANGUAGETOOL_HOME"),
                    QCoreApplication::applicationDirPath() + "/LanguageTool"};
#ifdef Q_OS_WIN
  homes << qEnvironmentVariable("ProgramFiles") + "/LanguageTool"
        << qEnvironmentVariable("LOCALAPPDATA") + "/Programs/LanguageTool";
#endif
  for (const auto &dir : homes) {
    const auto jar = dir + "/languagetool-commandline.jar";
    if (dir.isEmpty() || !QFileInfo::exists(jar))
      continue;
    auto runtime = QStandardPaths::findExecutable("java", {dir + "/runtime/bin"});
    if (runtime.isEmpty())
      runtime = QStandardPaths::findExecutable("java");
    if (runtime.isEmpty() && qEnvironmentVariableIsSet("JAVA_HOME"))
      runtime = QStandardPaths::findExecutable("java", {qEnvironmentVariable("JAVA_HOME") + "/bin"});
    if (!runtime.isEmpty())
      return {runtime, "-Djava.awt.headless=true", "-Dfile.encoding=UTF-8", "-jar", jar};
  }
  return {};
}

static QString languageName(const QString &tag) {
  // LanguageTool variants whose meaning isn't described by the locale alone.
  if (tag == "de-DE-x-simple-language") return "简明德语（德国）";
  if (tag == "ca-ES-balear") return "加泰罗尼亚语（巴利阿里群岛）";
  if (tag == "ca-ES-valencia") return "加泰罗尼亚语（巴伦西亚）";
  if (tag == "pt-AO") return "葡萄牙语（安哥拉，旧拼写）";
  if (tag == "pt-MZ") return "葡萄牙语（莫桑比克，旧拼写）";
  const icu::Locale locale(tag.toLatin1().constData());
  icu::UnicodeString name;
  locale.getDisplayName(icu::Locale::getSimplifiedChinese(), name);
  return QString::fromUtf16(name.getBuffer(), name.length());
}

void loadLanguages(QMenu *menu, const QString &selected, std::function<void(QString)> changed) {
  if (!menu->actions().isEmpty())
    return;
  auto *group = new QActionGroup(menu);
  const auto add = [menu, group, selected](const QString &label, const QString &tag) {
    auto *action = menu->addAction(label);
    group->addAction(action);
    action->setCheckable(true);
    action->setData(tag);
    action->setChecked(selected == tag);
  };
  add("自动检测", "auto");
  QObject::connect(group, &QActionGroup::triggered, menu, [changed](QAction *a) { changed(a->data().toString()); });
  auto args = command();
  if (args.isEmpty())
    return;
  const auto program = args.takeFirst();
  auto *watch = new QFutureWatcher<QStringList>(menu);
  QObject::connect(watch, &QFutureWatcher<QStringList>::finished, menu, [watch, add, group, changed] {
    watch->deleteLater();
    const auto lines = watch->result();
    for (const auto &line : lines) {
      const auto tag = line.section(' ', 0, 0);
      if (tag.size() < 2 || !tag.front().isLower() || !line.contains(' '))
        continue;
      if (tag == "en" && std::any_of(lines.cbegin(), lines.cend(), [](const auto &s) { return s.startsWith("en-US "); }))
        continue;
      // Keep existing preference keys independent of the translated label.
      const auto key = tag == "zh-CN" || tag == "ja-JP" || tag == "en-US" ? tag.left(2) : tag;
      add(languageName(tag) + " (" + tag + ")", key);
    }
    if (!group->checkedAction() && group->actions().size() > 1) {
      group->actions().first()->setChecked(true);
      changed("auto");
    }
  });
  watch->setFuture(QtConcurrent::run([program, args]() mutable -> QStringList {
    QProcess process;
    process.setStandardErrorFile(QProcess::nullDevice());
    process.start(program, args << "--list");
    if (!process.waitForFinished(15000)) {
      process.kill();
      return {};
    }
    return QString::fromUtf8(process.readAllStandardOutput()).remove('\r').split('\n');
  }));
}

QString detect(QStringView sentence) {
  bool han = false, asciiLettersOnly = true, letters = false;
  for (const auto ch : sentence) {
    const auto script = ch.script();
    if (script == QChar::Script_Hiragana || script == QChar::Script_Katakana)
      return "ja";
    han |= script == QChar::Script_Han;
    if (ch.isLetter() && ch.unicode() > 127)
      asciiLettersOnly = false;
    letters |= ch.isLetter();
  }
  // LanguageTool's statistical detector is unreliable for short Latin fragments.
  if (han) return "zh";
  if (letters && asciiLettersOnly && sentence.size() < 24) return "en";
  return letters ? "auto" : QString();
}

// All text analysis, IPC, JSON parsing and caching stay on one low-priority
// thread. Only immutable strings and UTF-16 offsets cross the GUI boundary.
class ResultCache {
  QCache<QString, QByteArray> memory{16 << 20};
  QString root;
  QString path(const QString &key) const {
    return QDir(root).filePath("grammar-" + key + ".json");
  }
  void remember(const QString &key, const QByteArray &data) {
    AppCache::retain(memory, key, new QByteArray(data), 128 + 2 * key.size() + data.size());
  }
public:
  void setPublic(bool enabled) {
    root = enabled ? AppCache::directory("grammar") : QString();
  }
  bool read(const QString &key, QStringView sentence, QList<Issue> &out) {
    if (root.isEmpty())
      return false;
    QByteArray bytes;
    if (auto *hit = memory.object(key)) {
      bytes = *hit;
    } else {
      QFile file(path(key));
      const QFileInfo info(file);
      if (!info.isFile() || info.isSymLink() || info.size() > (16 << 20) ||
          info.lastModified() < QDateTime::currentDateTimeUtc().addDays(-30) || !file.open(QIODevice::ReadOnly))
        return false;
      bytes = file.readAll();
      remember(key, bytes);
    }
    const auto data = QJsonDocument::fromJson(bytes);
    if (!data.isArray())
      return false;
    for (const auto &entry : data.array()) {
      const auto row = entry.toArray();
      if (row.size() != 6 || !row[5].isArray())
        return false;
      const int start = row[0].toInt(-1), end = row[1].toInt(-1);
      if (start < 0 || end <= start || end > sentence.size() || !row[2].isString() || !row[3].isString())
        return false;
      Issue issue{start, end, row[2].toString(), sentence.sliced(start, end - start).toString(), {}};
      if (!row[3].toString().isEmpty())
        issue.rules.insert(row[3].toString(), row[4].toString());
      for (const auto &word : row[5].toArray())
        issue.suggestions.append(word.toString());
      out.append(std::move(issue));
    }
    return true;
  }
  void write(const QString &key, const QList<Issue> &items) {
    if (root.isEmpty())
      return;
    QJsonArray rows;
    for (const auto &item : items) {
      const auto rule = item.rules.isEmpty() ? QStringLiteral("") : item.rules.firstKey();
      rows.append(QJsonArray{item.start, item.end, item.message, rule, item.rules.value(rule),
                             QJsonArray::fromStringList(item.suggestions)});
    }
    const auto bytes = QJsonDocument(rows).toJson(QJsonDocument::Compact);
    if (bytes.size() > (16 << 20))
      return;
    remember(key, bytes);
    QSaveFile file(path(key));
    if (!QFileInfo(file.fileName()).isSymLink() && file.open(QIODevice::WriteOnly) &&
        file.write(bytes) == bytes.size() && file.commit())
      AppCache::accountGenerated<AppCache::Generated::Grammar>(QDir(root), bytes.size());
  }
};

class Worker : public QObject {
  Q_OBJECT
  struct Sentence {
    int offset;
    QString text, key;
  };
  struct Batch {
    QString language, input;
    QList<Sentence> sentences;
  };
  QList<Batch> queue;
  QList<Issue> issues;
  // Reuse unchanged sentences (including clean ones) in the last checked range.
  QHash<QString, QList<Issue>> checked;
  QHash<QString, QList<int>> pending;
  ResultCache cache;
  void appendIssues(int pos, const QList<Issue> &matches) {
    for (auto item : matches) {
      item.start += pos;
      item.end += pos;
      issues.append(std::move(item));
    }
  }
  QProcess *worker = nullptr;
  QTimer timeout{this};
  quint64 id = 0;
  void next();
  void collect(const Passage &part, const QString &language, const QByteArray &version,
               bool force, QHash<QString, QList<Issue>> &retained);
  void receive(int exitCode);
  void fail();
public:
  std::atomic<quint64> current{0};
  Worker() {
    timeout.setSingleShot(true);
    connect(&timeout, &QTimer::timeout, this, &Worker::fail);
  }
  ~Worker() override { stop(true); }
  void check(quint64 request, const QList<Passage> &parts, const QString &language, bool disk, bool force);
  void stop(bool clearCache);
signals:
  void ready(quint64 request, const QList<GrammarCheck::Issue> &issues, const QString &error);
};

Engine::Engine() {
  snapshotTimer.setSingleShot(true);
  connect(&snapshotTimer, &QTimer::timeout, this, &Engine::snapshot);
}

Engine::~Engine() {
  stop();
  thread.quit();
  thread.wait();
}

void Engine::stop() {
  cancel(true);
  full = true;
  dirty.clear();
  results.clear();
}

void Engine::cancel(bool clearCache) {
  if (!running && !clearCache)
    return;
  running = false;
  snapshotTimer.stop();
  block = {};
  ++generation;
  if (worker) {
    worker->current = generation;
    QMetaObject::invokeMethod(worker, [w = worker, clearCache] { w->stop(clearCache); }, Qt::QueuedConnection);
  }
}

static void appendProse(QString &text, const QTextBlock &block, int base) {
  if (Markdown::code(block))
    return;
  for (auto it = block.begin(); !it.atEnd(); ++it) {
    const auto frag = it.fragment();
    if (frag.charFormat().fontFixedPitch())
      continue;
    text.resize(frag.position() - base, '\n');
    text += frag.text();
  }
}

static bool sameProse(const QTextBlock &a, const QTextBlock &b) {
  if (!a.isValid() || a.length() != b.length())
    return false;
  QString before, after;
  appendProse(before, a, a.position());
  appendProse(after, b, b.position());
  return before == after;
}

void Engine::edited(QTextDocument *doc, int pos, int removed, int added, const QTextBlock &old) {
  cancel();
  if (full)
    return;
  const auto first = doc->findBlock(pos);
  const auto last = doc->findBlock(qMin(pos + added, doc->characterCount() - 1));
  if (!first.isValid() || !last.isValid() || pos + added > doc->characterCount()) {
    full = true;
    dirty.clear();
    results.clear();
    return;
  }
  const int delta = added - removed;
  int start = first.position(), end = last.position() + last.length();
  // Qt reports whole paragraphs when a split/join also changes their format.
  // Compare the affected edges with the pre-edit undo mirror, including code
  // exclusions, before discarding any diagnostics.
  if (old.isValid() && old.position() == start && sameProse(old, first))
    start += first.length();
  if (old.isValid() && start <= last.position() && start <= last.position() - delta) {
    const auto tail = old.document()->findBlock(last.position() - delta);
    if (tail.isValid() && tail.position() == last.position() - delta && sameProse(tail, last))
      end = last.position();
  }
  const int oldEnd = end - delta;
  auto lower = [this](int p) {
    return std::lower_bound(results.cbegin(), results.cend(), p,
                            [](const Issue &item, int at) { return item.start < at; }) - results.cbegin();
  };
  const auto from = lower(start), to = lower(oldEnd);
  if (to > from)
    results.remove(from, to - from);
  if (delta)
    for (auto i = from; i < results.size(); ++i) {
      results[i].start += delta;
      results[i].end += delta;
    }

  // Keep disjoint edits separate across the debounce interval. An interrupted
  // request stays dirty until its results have actually reached the editor.
  QList<Passage> next;
  auto append = [&](int a, int b) {
    if (a >= b || (b - a == 1 && doc->findBlock(a).length() == 1))
      return;
    if (!next.isEmpty() && a <= next.last().end)
      next.last().end = qMax(next.last().end, b);
    else
      next.append(Passage{a, b, {}});
  };
  for (const auto &part : std::as_const(dirty))
    if (part.start < start)
      append(part.start, qMin(part.end, start));
  append(start, end);
  for (const auto &part : std::as_const(dirty))
    if (part.end > oldEnd)
      append(qMax(part.start, oldEnd) + delta, part.end + delta);
  dirty.swap(next);
}

void Engine::check(QTextDocument *doc, const QString &tag, bool disk, bool force) {
  cancel();
  if (full || force || language != tag || disk != useDisk) {
    full = true;
    results.clear();
    dirty = {{0, doc->characterCount(), {}}};
  }
  if (dirty.isEmpty())
    return;
  language = tag;
  useDisk = disk;
  rebuild = force;
  running = true;
  passage = 0;
  block = doc->findBlock(dirty.first().start);
  snapshot();
}

void Engine::snapshot() {
  // QTextDocument is GUI-owned. Yield between short slices, preserving offsets
  // even for skipped fences, table delimiters and embedded formula objects.
  QElapsedTimer budget;
  budget.start();
  while (passage < dirty.size() && block.isValid()) {
    auto &part = dirty[passage];
    if (block.position() == part.start)
      part.text.clear();
    appendProse(part.text, block, part.start);
    if (block.position() + block.length() < part.end)
      block = block.next();
    else if (++passage < dirty.size())
      block = block.document()->findBlock(dirty.at(passage).start);
    else
      block = {};
    if (budget.elapsed() >= 2) {
      snapshotTimer.start(0);
      return;
    }
  }
  submit();
}

void Engine::submit() {
  if (!worker) {
    worker = new Worker;
    worker->moveToThread(&thread);
    connect(&thread, &QThread::finished, worker, &QObject::deleteLater);
    connect(worker, &Worker::ready, this, [this](quint64 request, const QList<Issue> &items, const QString &error) {
      if (request != generation)
        return;
      running = false;
      if (error.isEmpty()) {
        full = false;
        dirty.clear();
        if (!items.isEmpty()) {
          const auto count = results.size();
          results.append(items);
          if (count)
            std::inplace_merge(results.begin(), results.begin() + count, results.end(),
                               [](const Issue &a, const Issue &b) { return a.start < b.start; });
        }
      }
      if (finished)
        finished(error);
    });
    thread.start(QThread::LowPriority);
  }
  worker->current = generation;
  QMetaObject::invokeMethod(worker, [w = worker, request = generation, parts = dirty, tag = language, disk = useDisk, force = rebuild] {
    w->check(request, parts, tag, disk, force);
  }, Qt::QueuedConnection);
}

void Worker::stop(bool clearCache) {
  timeout.stop();
  if (worker) {
    worker->disconnect(this);
    connect(worker, &QProcess::finished, worker, &QObject::deleteLater);
    worker->kill();
    if (worker->state() == QProcess::NotRunning)
      worker->deleteLater();
    worker = nullptr;
  }
  queue.clear();
  pending.clear();
  issues.clear();
  if (clearCache)
    checked.clear();
}

void Worker::fail() {
  stop(false);
  emit ready(id, {}, "LanguageTool 检查失败，请检查本地安装和 Java 运行时");
}

void Worker::check(quint64 request, const QList<Passage> &parts, const QString &language, bool disk, bool force) {
  if (request != current)
    return;
  id = request;
  const auto args = command();
  if (args.isEmpty()) {
    emit ready(id, {}, "未找到本地 LanguageTool");
    return;
  }
  cache.setPublic(disk);
  if (force)
    checked.clear();
  const QFileInfo executable(args.last());
  const auto version = "v2:" + executable.absoluteFilePath().toUtf8() + ':' +
                       QByteArray::number(executable.lastModified().toMSecsSinceEpoch()) + ':';
  QHash<QString, QList<Issue>> retained;
  for (const auto &part : parts) {
    if (id != current)
      return;
    collect(part, language, version, force, retained);
  }
  checked.swap(retained);
  next();
}

void Worker::collect(const Passage &passage, const QString &language, const QByteArray &version,
                     bool force, QHash<QString, QList<Issue>> &retained) {
  const auto &text = passage.text;
  // Never send code or formula placeholders to the checker. Keep UTF-16
  // positions in the original document, independent of the language batches.
  QTextBoundaryFinder finder(QTextBoundaryFinder::Sentence, text);
  int start = 0;
  for (int end = finder.toNextBoundary(); end >= 0; start = end, end = finder.toNextBoundary()) {
    if (id != current)
      return;
    const auto sentence = QStringView(text).sliced(start, end - start);
    const auto lang = language == "auto" ? detect(sentence) : language;
    if (lang.isEmpty())
      continue;
    for (auto part : sentence.split(QChar::ObjectReplacementCharacter, Qt::SkipEmptyParts)) {
      part = part.trimmed();
      if (part.isEmpty())
        continue;
      const int pos = passage.start + int(part.data() - text.constData());
      const auto key = QString::fromLatin1(QCryptographicHash::hash(
          version + lang.toUtf8() + ':' + part.toUtf8(), QCryptographicHash::Sha256).toHex());
      if (auto existing = retained.constFind(key); existing != retained.cend()) {
        appendIssues(pos, existing.value());
        continue;
      }
      const auto found = checked.constFind(key);
      if (found != checked.cend()) {
        retained.insert(key, found.value());
        appendIssues(pos, found.value());
        continue;
      }
      auto &positions = pending[key];
      positions.append(pos);
      if (positions.size() > 1)
        continue;
      QList<Issue> cached;
      if (!force && cache.read(key, part, cached)) {
        pending.remove(key);
        retained.insert(key, cached);
        appendIssues(pos, cached);
        continue;
      }
      auto batch = std::find_if(queue.rbegin(), queue.rend(), [&](const Batch &b) {
        return b.language == lang && b.input.size() + part.size() < 64000;
      });
      if (batch == queue.rend()) {
        queue.append(Batch{lang, {}, {}});
        batch = queue.rbegin();
      }
      if (!batch->input.isEmpty())
        batch->input += "\n\n";
      batch->sentences.append({int(batch->input.size()), part.toString(), key});
      batch->input += part;
    }
  }
}

void Worker::next() {
  if (id != current)
    return;
  if (queue.isEmpty()) {
    std::stable_sort(issues.begin(), issues.end(), [](const auto &a, const auto &b) {
      return a.start == b.start ? a.end < b.end : a.start < b.start;
    });
    // Different LanguageTool rules may flag exactly the same word.
    int kept = 0;
    for (int i = 0; i < issues.size(); ++i) {
      if (kept && issues[kept - 1].start == issues[i].start && issues[kept - 1].end == issues[i].end) {
        issues[kept - 1].rules.insert(issues[i].rules);
        for (const auto &word : std::as_const(issues[i].suggestions))
          if (!issues[kept - 1].suggestions.contains(word) && issues[kept - 1].suggestions.size() < 5)
            issues[kept - 1].suggestions.append(word);
        continue;
      }
      if (kept != i)
        issues[kept] = std::move(issues[i]);
      ++kept;
    }
    issues.resize(kept);
    emit ready(id, issues, {});
    issues.clear();
    return;
  }
  auto args = command();
  if (args.isEmpty())
    return fail();
  const auto program = args.takeFirst();
  const auto &batch = queue.first();
  if (batch.language == "auto")
    args << "--autoDetect";
  else
    args << "-l" << (batch.language == "ja" ? "ja-JP" : batch.language == "zh" ? "zh-CN" :
                     batch.language == "en" ? "en-US" : batch.language);
  args << "-c" << "utf-8" << "--json" << "-";
  worker = new QProcess(this);
  worker->setStandardErrorFile(QProcess::nullDevice());
  connect(worker, &QProcess::errorOccurred, this, &Worker::fail);
  connect(worker, &QProcess::finished, this, &Worker::receive);
  timeout.start(60000);
  worker->start(program, args);
  if (worker) {
    worker->write(batch.input.toUtf8());
    worker->closeWriteChannel();
  }
}

void Worker::receive(int exitCode) {
  timeout.stop();
  if (id != current)
    return stop(false);
  // The automatic detector may print a warning line before its JSON.
  const auto output = worker->readAllStandardOutput();
  const auto data = QJsonDocument::fromJson(output.mid(output.indexOf('{'))).object();
  worker->deleteLater();
  worker = nullptr;
  if (exitCode || !data.value("matches").isArray())
    return fail();
  const auto batch = queue.takeFirst();
  const auto tag = data.value("language").toObject().value("code").toString(batch.language);
  QList<QList<Issue>> perSentence(batch.sentences.size());
  for (const auto &value : data.value("matches").toArray()) {
    if (id != current)
      return;
    const auto match = value.toObject();
    const int offset = match.value("offset").toInt(-1);
    const int length = match.value("length").toInt();
    auto it = std::upper_bound(batch.sentences.cbegin(), batch.sentences.cend(), offset,
                               [](int p, const Sentence &s) { return p < s.offset; });
    if (it == batch.sentences.cbegin() || length <= 0)
      continue;
    --it;
    const int from = offset - it->offset;
    if (length > it->text.size() - from)
      continue;
    auto message = match.value("message").toString().replace("\"\"", "\"");
    QStringList suggestions;
    for (auto r : match.value("replacements").toArray()) {
      const auto word = r.toObject().value("value");
      if (word.isString() && !suggestions.contains(word.toString()))
        suggestions << word.toString();
      if (suggestions.size() == 5)
        break;
    }
    if (!suggestions.isEmpty() && !message.contains(suggestions.first()))
      message += " → " + suggestions.mid(0, 3).join("、");
    const auto rule = match.value("rule").toObject();
    const auto ruleId = rule.value("id").toString();
    Issue issue{from, from + length, message, it->text.mid(from, length), {}, suggestions};
    if (!ruleId.isEmpty())
      issue.rules.insert(tag + "/" + ruleId, rule.value("description").toString());
    perSentence[it - batch.sentences.cbegin()].append(std::move(issue));
  }
  for (int i = 0; i < batch.sentences.size(); ++i) {
    if (id != current)
      return;
    const auto &s = batch.sentences.at(i);
    const auto positions = pending.take(s.key);
    for (int pos : positions)
      appendIssues(pos, perSentence.at(i));
    checked.insert(s.key, perSentence.at(i));
    cache.write(s.key, perSentence.at(i));
  }
  next();
}
} // namespace GrammarCheck

#include "grammarcheck.moc"
