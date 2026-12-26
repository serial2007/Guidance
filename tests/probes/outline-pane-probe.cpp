#include "tests/probe.h"
#include <iostream>
#include <QtTest/QTest>

namespace outline_pane_probe {
static void req(bool c,const char*m){if(!c){std::cerr<<"FAIL "<<m<<"\n";exit(1);}}
static void fencedOutline() {
  const QString payload = QStringLiteral("## Hidden\n[ref]: hidden\nFake\n===\n```\n~~~js\n").repeated(5000);
  Logical::SemanticLines lines;
  lines.reset("# Before\n\n`````cpp\n" + payload + "`````\n\n## After\nSetext\n===\n");
  Logical::SourceOutline outline;
  outline.reset(lines);
  const int close = lines.rows()-6;
  LayoutTrace::Sample work;
  QScopedValueRollback<LayoutTrace::Sample *> scope(LayoutTrace::current, &work);
  auto verify = [&](bool closed) {
    QList<int> visited;
    int fences = 0;
    outline.visitRows([&](int row) { visited.append(row); }, [&](int row) {
      ++fences;
      const auto span = lines.fenceAt(row);
      req(row == 2 && span.first == row && span.closed == closed, "visited a fence inside the payload");
      return span.end;
    });
    const QList<int> shown = closed ? QList<int>{0, close+2, close+3, close+4} : QList<int>{0};
    req(visited == shown && fences == 1, "outline visited hidden rows or skipped a real heading");
  };
  verify(true);
  const int at = lines.position(close);
  for (bool restore : {false, true}) {
    req(lines.replace(at, int(!restore), restore ? "`" : ""), "change closing width");
    outline.change(lines, close, 1, 1);
    verify(restore);
  }
  req(work.outlineIndexed == 2, "changing one delimiter reindexed the payload");
}
static void preparedOutline() {
  QString text = "# One\n\nSetext\n---\n### Previous\n===\n~~~cpp\n/*\n*/\n~~~\n[link]: x\n\n" +
                 QStringLiteral("plain\n").repeated(300);
  Logical::SourceOutline prepared, active;
  LayoutTrace::Sample work;
  QScopedValueRollback<LayoutTrace::Sample *> scope(LayoutTrace::current, &work);
  const QList<int> expected{0,2,3,4,5,6,9,10};
  QList<int> ranks;
  {
    Logical::SemanticLines lines;
    lines.reset(text);
    int seen = 0;
    lines.forEachLine([&](int row, QStringView line) {
      req(row == seen++ && line == lines.line(row), "ordered semantic lines include final blank");
    });
    prepared.reset(lines);
    prepared.visitRows([&](int row) { ranks.append(row); });
    req(ranks == expected && seen == lines.rows() && work.outlineIndexed == seen,
        "semantic outline indexes each row once and deduplicates Setext predecessors");
    using Change = Logical::SourceOutline::Change;
    const int at = lines.position(12);
    work.outlineIndexed = 0;
    req(lines.replace(at,0,"New\n===\n") && prepared.change(lines,12,0,2) == Change::Structural,
        "insert two lines before the source widget exists");
    ranks.clear();
    prepared.visitRows([&](int row) { ranks.append(row); });
    req(ranks == expected + QList<int>{12,13}, "new Setext title uses physical ranks");
    req(lines.replace(at,8,{}) && prepared.change(lines,12,2,0) == Change::Structural &&
        lines.replace(at,5,"longer") && prepared.change(lines,12,1,1) == Change::None &&
        work.outlineIndexed == 3, "semantic updates index only inserted rows");
    text.replace(at,5,"longer");
  }
  QTextDocument doc;
  doc.setLayoutEnabled(false);
  doc.setPlainText(text + "x");
  req(!active.adopt(prepared, &doc), "reject same row count with a different source length");
  doc.setPlainText(text);
  work.outlineIndexed = 0;
  req(active.adopt(prepared, &doc) && active.canRestart(&doc), "transfer prepared syntax index");
  ranks.clear();
  active.visit(&doc, [&](const QTextBlock &block) { ranks.append(block.blockNumber()); });
  req(ranks == expected && !work.outlineIndexed && active.before(doc.findBlockByNumber(8)).opener == 6,
      "first Qt visit reuses markers and lexer state");
  QTextCursor edit(doc.findBlockByNumber(12));
  const int at = edit.position();
  edit.insertText("# ");
  req(active.change(&doc, at, 2) == Logical::SourceOutline::Change::Local && work.outlineIndexed == 1,
      "first edit after adoption splices one row");
  ranks.clear();
  active.visitRows([&](int row) { ranks.append(row); });
  req(ranks == expected + QList<int>{12}, "new heading after adoption");
}
int run(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 preparedOutline();
 fencedOutline();
 QString dir=data.path()+"/store";QString md=data.path()+"/note.md";{QFile f(md);req(f.open(QIODevice::WriteOnly),"write md");f.write("# H1\n\ntext\n\n## H2\n\n### (a) $x(t)=e^{-at}u(-t),\\ a>0$\n\n### **(b)** $x$ and $y$\n\n### $z$\n");f.close();}
 NotebookWindow d(dir,md);req(d.start(),"start");d.resize(1000,600);d.show();app.processEvents();
 auto *outline = d.findChild<QTreeWidget *>("headingOutline");
 req(outline && outline->isVisible(), "outline visible in markdown mode");
 auto *root = outline->topLevelItem(0);
 req(outline->topLevelItemCount() == 1 && root->text(0) == "H1" &&
     root->childCount() == 1 && root->isExpanded(), "top-level heading");
 auto *branch = root->child(0);
 req(branch->text(0) == "H2" && branch->isExpanded() && branch->childCount() == 3,
     "nested section with three headings");
 req(branch->child(0)->text(0) == R"((a) x(t)=e^{-at}u(-t),\ a>0)" &&
     branch->child(1)->text(0) == "(b) x and y" && branch->child(2)->text(0) == "z",
     "outline shows formula source without placeholders or delimiters");
  req(branch->child(0)->toolTip(0) == branch->child(0)->text(0), "full formula tooltip");
  auto labels = [](QTreeWidget *tree) {
    QStringList result;
    for (QTreeWidgetItemIterator i(tree); *i; ++i) {
      auto *item=*i;
      req(item->toolTip(0)==item->text(0), "outline tooltip matches label");
      result << QString::number(item->data(0,Qt::UserRole+1).toInt()) + ":" + item->text(0);
    }
    return result;
  };
  const auto visual = labels(outline);
 auto trigger = [&](QString name) {
   for (auto *action : d.findChildren<QAction *>())
     if (action->text() == name) {
       action->trigger();
       app.processEvents();
       return;
     }
   req(false, "missing outline action");
 };
 auto *page = d.findChild<QTextEdit *>();
 QTest::mouseClick(outline->viewport(), Qt::LeftButton, {},
                   outline->visualItemRect(branch).center());
 req(page->textCursor().selectedText() == "H2", "click jumps to heading");
 auto atTop = [&](auto *view) {
   app.processEvents();
   const auto start = QTextCursor(view->textCursor().block());
   const int y = view->cursorRect(start).top();
   return y >= 0 && y <= 1;
 };
 req(atTop(page), "visible heading moves to top");
 branch->setExpanded(false);
 req(root->isExpanded() && !branch->isExpanded(), "fold only one branch");
 trigger("全部折叠");
 req(!root->isExpanded() && !branch->isExpanded(), "collapse all");
 trigger("全部展开");
 req(root->isExpanded() && branch->isExpanded(), "expand all");
 trigger("默认折叠");
 req(!root->isExpanded() && !preferences().value("outlineExpanded").toBool(), "save collapsed default");
 trigger("全部展开");
 req(root->isExpanded() && !preferences().value("outlineExpanded").toBool(), "one-off expansion");
  trigger("源码");
  req(labels(outline)==visual, "source outline preserves formatted and formula headings");
 req(outline->topLevelItemCount() == 1 && outline->topLevelItem(0)->childCount() == 1 &&
     outline->topLevelItem(0)->isExpanded(), "source outline tracks hierarchy");
 auto *src = d.findChild<QMarkdownTextEdit *>();
 outline->itemClicked(outline->topLevelItem(0)->child(0), 0);
 req(src->textCursor().selectedText() == "## H2", "source jumps to heading line");
 req(atTop(src), "source heading moves to top");
 trigger("源码");
 if (qEnvironmentVariableIsSet("GUIDANCE_GRID_SHOTS"))
   outline->parentWidget()->grab().save(qEnvironmentVariable("GUIDANCE_GRID_SHOTS") + "/outline.png");
 auto verifyEdge = [&](NotebookWindow &window) {
   auto *split=window.findChild<QSplitter*>("outlineSplit");
   req(split && split->handle(1)->isVisible(),"outline resize handle");
   auto *handle=split->handle(1);
   const auto shot=handle->grab().toImage();
   req(shot.width()>=4 && shot.height()>50,"draggable width");
   for(int y=0; y<shot.height(); ++y)
     req(shot.pixelColor(shot.width()-1,y)==QColor("#b4b4b4"),"unbroken outline right border");
 };
 verifyEdge(d);
 QAction*act=nullptr;for(auto*a:d.findChildren<QAction*>())if(a->text()=="大纲")act=a;req(act&&act->isChecked(),"outline action checked");
 act->trigger();
 req(!preferences().contains("navigation"),"file outline toggle leaves library preference alone");
 req(d.close(), "close with outline hidden");
 {
   NotebookWindow reopened(dir, md);
   req(reopened.start(), "reopen standalone");
   reopened.show();
   app.processEvents();
   auto *pane = reopened.findChild<QTreeWidget *>("headingOutline");
   req(pane && !pane->isVisible(), "standalone respects saved hidden outline");
   reopened.close();
 }
 // normal mode optional
 QDir().mkpath(dir+"/normal");NotebookWindow d2(dir+"/normal");app.processEvents();req(d2.start(),"start normal");d2.resize(1000,600);d2.show();app.processEvents();
 auto *out2 = d2.findChild<QTreeWidget *>("headingOutline");
 req(out2&&!out2->isVisible(),"normal mode outline optional hidden default");
 for(auto*a:d2.findChildren<QAction*>())if(a->text()=="大纲"){a->trigger();break;}
  app.processEvents();req(out2->isVisible(),"normal mode outline can be enabled");
 verifyEdge(d2);
 {
   const auto txt=data.filePath("another.txt");
   req(MdStore::writeBytes(txt,"# Text"),"create txt");
   NotebookWindow other(dir,txt);
   req(other.start(),"open txt");
   other.show();
   app.processEvents();
   req(!other.findChild<QTreeWidget *>("headingOutline")->isVisible() && out2->isVisible(),
       "TXT uses MD sidebar settings while normal window stays visible");
   other.close();
 }
 Editor *editor = nullptr;
 for (auto *widget : d2.findChildren<QWidget *>())
   if ((editor = dynamic_cast<Editor *>(widget))) break;
  req(editor, "editor");
  const QString styled = "# **粗体** *斜体* `a_b` &amp; [链接](https://example.com) ###\n\n"
      "## <span style=\"color:#123456\">颜色</span> $a_i+b_j$ `**literal**`\n\n"
      "```md\n# hidden\n```\n\n**下划线标题**\n----\n\n"
      "### \\*星号\\* ~~删除~~ ![图标](small.png)\n";
  editor->load(styled, {});
  const auto expected=labels(out2);
  req(expected.size()==4 && expected.first()=="1:粗体 斜体 a_b & 链接" &&
      expected.at(1)=="2:颜色 a_i+b_j **literal**","rendered titles");
  out2->topLevelItem(0)->setExpanded(true);
  out2->setCurrentItem(out2->topLevelItem(0)->child(0));
  editor->showSource(true);
  req(labels(out2)==expected && out2->topLevelItem(0)->isExpanded(), "same hierarchy and text in source");
  req(out2->currentItem()==out2->topLevelItem(0)->child(0), "current branch survives switch");
  auto *source=dynamic_cast<MarkdownSourceEdit *>(d2.findChild<QMarkdownTextEdit *>());
  out2->itemClicked(out2->currentItem(),0);
  req(source->textCursor().selectedText()==styled.section('\n',2,2), "source jump keeps markup");
  source->insertPlainText("## **修改** [label](target) $x_{i+1}$");
  req(QTest::qWaitFor([&]{return labels(out2).contains("2:修改 label x_{i+1}");}),
      "editing source refreshes formatted label");
  const auto edited=labels(out2);
  editor->showSource(false);
  req(labels(out2)==edited, "edited outline matches rendering");
 {
   const QString spacer = QStringLiteral("正文 Text 在标题之间保留定位信息。\n\n");
   const QString sample = "# 同名\n\n" + spacer.repeated(65) + "# 同名\n\n" + spacer.repeated(65);
   editor->load(sample, {});
   app.processEvents();
   auto *rich = dynamic_cast<WritingPage *>(d2.findChild<QTextEdit *>());
   const bool paired = rich->viewpoint().windowed();
   if (qEnvironmentVariableIntValue("GUIDANCE_WINDOWED_EDIT") == 1)
     req(paired, "expected a projected outline fixture");
   req(out2->topLevelItemCount()==2, "two equal titles");
   const QPersistentModelIndex row = out2->model()->index(1,0);
   for (int i = 0; i < 6; ++i) {
     const bool raw = !(i%2);
     LayoutTrace::Sample work;
     work.event.start();
     QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
     editor->showSource(raw);
     auto *item = out2->topLevelItem(1);
     const auto c = item->data(0, Qt::UserRole).value<QTextCursor>();
     auto *doc = raw ? source->document() : rich->document();
     req(!c.isNull() && c.document() == doc && c == QTextCursor(doc->find("同名", doc->find("同名")).block()),
         "the second equal heading targets its own document and occurrence");
     if (paired)
       req(row.isValid() && row == out2->model()->index(1,0) && !work.outlineBuilds,
           "changing views must reuse an identical outline");
     out2->itemClicked(item,0);
     req((raw ? source->textCursor() : rich->textCursor()).block() == c.block(), "paired outline jumps to second occurrence");
   }
   editor->showSource(true);
   {
     LayoutTrace::Sample work;
     work.event.start();
     QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current, &work);
     const QPersistentModelIndex rawRow = out2->model()->index(1,0);
     auto prose = source->document()->find("Text");
     prose.insertText("改写");
     prose.insertBlock();
     prose.insertText("插入段落");
     QTest::qWait(220);
     auto *second = out2->topLevelItem(1);
     const auto target = second->data(0, Qt::UserRole).value<QTextCursor>();
     req(!work.outlineBuilds && rawRow.isValid() && target.block() ==
         source->document()->find("同名", source->document()->find("同名")).block(),
         "ordinary source input and line splits keep heading cursors without a delayed scan");
   }
   LayoutTrace::Sample headingEdit;
   QScopedValueRollback<LayoutTrace::Sample *> scope(LayoutTrace::current, &headingEdit);
   auto title = source->document()->find("同名");
   title.insertText("已修改");
   req(QTest::qWaitFor([&]{ return out2->topLevelItem(0)->text(0) == "已修改"; }),
       "editing invalidates paired heading targets");
   req(headingEdit.outlineIndexed <= 2 && headingEdit.outlineVisited == 2,
       "a heading edit must visit only the two structural lines");
   editor->showSource(false);
   req(out2->topLevelItem(0)->text(0) == "已修改" && out2->topLevelItem(1)->text(0) == "同名",
       "only one duplicate changed");
 }
 {
   editor->load("Plain\n===\n\nParagraph\n\n# Visible\n", {});
   editor->showSource(true);
   auto replace = [&](QString old, QString text) {
     auto c = source->document()->find(old);
     req(!c.isNull(), "source outline fixture");
     c.insertText(text);
   };
   replace("Plain", "Title");
   req(QTest::qWaitFor([&]{ return out2->topLevelItem(0)->text(0) == "Title"; }),
       "Setext title is determined by the next line");
   replace("Paragraph", "~~~");
   req(QTest::qWaitFor([&]{ return out2->topLevelItemCount() == 1; }), "added fence hides heading");
   replace("~~~", "Paragraph");
   req(QTest::qWaitFor([&]{ return out2->topLevelItemCount() == 2; }), "removed fence reveals heading");
   replace("# Visible", "ordinary");
   req(QTest::qWaitFor([&]{ return out2->topLevelItemCount() == 1; }), "old heading removed");
   editor->showSource(false);
 }
 {
   // No possible title or reference follows this edit. Even the delayed
   // outline refresh must leave all the other fence markers alone.
   const QString sample = "# Fixed\n\nopening\n\ninside\n\n" +
       QStringLiteral("~~~\nplain\n~~~\n\n").repeated(96);
   editor->load(sample, {});
   editor->showSource(true);
   auto *raw = dynamic_cast<MarkdownSourceEdit *>(source);
   req(raw && labels(out2) == QStringList{"1:Fixed"}, "fence suffix fixture");
   auto replace = [&](const QString &old, const QString &next) {
     auto c = raw->document()->find(old);
     req(!c.isNull(), "fence edit target");
     c.insertText(next);
   };
   {
     LayoutTrace::Sample work;
     QScopedValueRollback<LayoutTrace::Sample *> scope(LayoutTrace::current, &work);
     for (bool open : {true, false, true}) {
       if (open) replace("opening", "```");
       else replace("```", "opening");
       const auto line = raw->document()->find("inside").block();
       req(raw->outlineIndex.extendedDamage() && raw->outlineIndex.canRestart(raw->document()) &&
           MarkdownHighlighter::isCodeBlock(raw->outlineIndex.before(line).previous) == open,
           "skipping the outline still updates the fence syntax");
     }
     QTest::qWait(220);
     req(!work.outlineBuilds && !work.outlineVisited && work.outlineIndexed <= 6 &&
         labels(out2) == QStringList{"1:Fixed"}, "fence-only suffix must not rescan markers");
   }
   replace("inside", "# Hidden");
   QTest::qWait(220);
   req(labels(out2) == QStringList{"1:Fixed"}, "new heading inside a deferred fence stays hidden");
   replace("```", "opening");
   req(QTest::qWaitFor([&]{ return labels(out2) == QStringList{"1:Fixed","1:Hidden"}; }),
       "removing a fence with a later candidate reveals that heading");
   editor->showSource(false);
 }
 {
   // Exercise the actual editor lookup, too. An unavailable prefix index
   // would yield the same titles by walking every marker in this fence.
   const auto sample = "# Start\n\n`````cpp\n" +
       QStringLiteral("# Hidden\n[ref]: url\nFake\n===\n```\n~~~py\n").repeated(1000) +
       "`````\n\n# After\n";
   editor->load(sample, {});
   editor->showSource(true);
   req(labels(out2) == QStringList{"1:Start", "1:After"}, "large fence outline");
   const int close = source->document()->blockCount()-4;
   for (bool restore : {false, true}) {
     LayoutTrace::Sample work;
     QScopedValueRollback<LayoutTrace::Sample *> scope(LayoutTrace::current, &work);
     QTextCursor c(source->document()->findBlockByNumber(close));
     if (restore) c.insertText("`"); else c.deleteChar();
     const auto want = restore ? QStringList{"1:Start", "1:After"} : QStringList{"1:Start"};
     req(QTest::qWaitFor([&] { return labels(out2) == want; }), "outline after a distant fence edit");
     req(work.outlineIndexed <= 2 && work.outlineVisited <= 3, "editor rescanned hidden headings");
   }
   editor->showSource(false);
 }
 for (bool rename : {false, true}) {
   // The heading moves while its update is pending. Two unrelated prose
   // edits cancel the line-count delta, but not the shift of this heading.
   const QString old = rename ? "## Old" : "target";
   const auto text = "# A\n\nleft\n\n" + old + "\n\nright\n\nspare\n\n# End" +
       QStringLiteral("\n\nOrdinary paragraph.").repeated(64);
   editor->load(text, {});
   const QPersistentModelIndex first = out2->model()->index(0, 0);
   editor->showSource(true);
   req(first.isValid() && first == out2->model()->index(0, 0), "paired outline before line shifts");
   auto *doc = source->document();
   const auto count = doc->blockCount();
   auto title = doc->find(old);
   auto split = doc->find("left");
   auto join = doc->find("right");
   req(!title.isNull() && !split.isNull() && !join.isNull(), "line shift fixture");
   const int original = title.blockNumber();
   // No event delivery between these three independent changes.
   title.insertText("## B");
   split.setPosition(split.selectionStart()+2);
   split.insertBlock();
   join.setPosition(join.selectionEnd());
   join.deleteChar();
   const auto moved = doc->find("## B").block();
   req(doc->blockCount()==count && moved.blockNumber()==original+1, "balanced edits moved the heading");
   req(QTest::qWaitFor([&] { return labels(out2)==QStringList{"1:A","2:B","1:End"}; }),
       "pending heading follows its row after a split and a join");
   auto *item = out2->topLevelItem(0)->child(0);
   req(item, "shifted heading retains the right parent");
   const auto target = item->data(0,Qt::UserRole).value<QTextCursor>();
   req(!target.isNull() && target.block()==moved, "shifted heading retains the right cursor");
   out2->itemClicked(item,0);
   req(source->textCursor().block()==moved && source->textCursor().selectedText()=="## B",
       "shifted heading jumps to the edited source line");
   editor->showSource(false);
   req(!editor->inSource() && labels(out2)==QStringList{"1:A","2:B","1:End"},
       "shifted outline matches the body");
 }
 {
   // Preserve the real item and scroll model for a distant duplicate.
   // Compare all parents, levels, labels and cursor targets with a fresh
   // Markdown parse, even after moving branches across skipped levels.
   const auto suffix = QStringLiteral("\n\n# 同名\n\n## 远方\n\n不相关的段落。").repeated(96);
   const auto prefix = QStringLiteral("# 同名\n\n## 前文\n\n#### 旧子项\n\n");
   const auto rest = QStringLiteral("\n\n##### 第五级\n\n#### 第四级\n\n### 第三级\n\n## 后文\n\n### 后文子项");
   auto text = prefix+"目标"+rest+suffix;
   editor->load(text, {});
   auto *rich = dynamic_cast<WritingPage *>(d2.findChild<QTextEdit *>());
   req(rich && rich->viewpoint().windowed(), "outline splice needs a windowed fixture");
   auto *last = out2->topLevelItem(out2->topLevelItemCount()-1);
   last->setExpanded(false);
   const QPersistentModelIndex remote = out2->model()->index(out2->topLevelItemCount()-1,0);
   auto compare = [&](bool raw) {
     QTextDocument oracle;
     oracle.setLayoutEnabled(false);
     Markdown::read(&oracle, text);
     const auto headings = Markdown::headings(&oracle);
     QVector<QTreeWidgetItem *> nodes;
     auto *doc = raw ? source->document() : rich->document();
     for (QTreeWidgetItemIterator it(out2); *it; ++it) {
       req(nodes.size()<headings.size(), "no phantom headings");
       const auto &h=headings.at(nodes.size());
       auto *item=*it;
       const auto c=item->data(0,Qt::UserRole).value<QTextCursor>();
       req(item->text(0)==h.title && item->toolTip(0)==h.title &&
           item->data(0,Qt::UserRole+1).toInt()==h.level &&
           item->parent()==(h.parent<0 ? nullptr : nodes.at(h.parent)), "outline splice hierarchy");
       req(!c.isNull() && c.document()==doc &&
           c.blockNumber()==h.block.blockNumber()*(raw ? 2 : 1), "outline splice cursor");
       nodes.append(item);
     }
     req(nodes.size()==headings.size() && remote.isValid() &&
         out2->topLevelItem(remote.row())==last && !last->isExpanded(), "preserve distant fold and identity");
   };
   for (int level : {3, 4, 3, 2, 4, 1, 6, 3, 0}) {
     editor->showSource(true);
     const auto prev = text.mid(prefix.size(), text.indexOf('\n',prefix.size())-prefix.size());
     const auto replacement = (level ? QString(level,'#')+" " : QString()) + "目标";
     QTextCursor edit(source->document());
     edit.setPosition(prefix.size());
     edit.setPosition(prefix.size()+prev.size(), QTextCursor::KeepAnchor);
     source->setTextCursor(edit);
     LayoutTrace::Sample work;
     QScopedValueRollback<LayoutTrace::Sample *> scope(LayoutTrace::current, &work);
     source->insertPlainText(replacement);
     text.replace(prefix.size(),prev.size(),replacement);
     if (level%2) {
       QTest::qWait(200);
       compare(true);
     }
     editor->showSource(false);
     if (editor->inSource() || work.outlineBuilds || work.outlineVisited ||
         work.outlinePatched < 1 || work.outlinePatched > 2)
       qFatal("heading %d: %d builds, %d visits, %d patches, %lld parse", level,
              work.outlineBuilds, work.outlineVisited, work.outlinePatched, work.parse);
     compare(false);
     req(editor->currentMarkdown()==text, "heading splice source bytes");
   }
 }
 const QString nested = "# A\n\n### Duplicate\n\n#### Nested\n\n## Duplicate\n\n### Child\n\n# B\n";
 editor->load(nested, {});
 req(out2->topLevelItemCount() == 2 && !out2->topLevelItem(0)->isExpanded() &&
     out2->topLevelItem(0)->childCount() == 2, "new document respects default and skipped levels");
 auto *first = out2->topLevelItem(0);
 first->setExpanded(true);
 first->child(1)->setExpanded(true);
 auto *body = dynamic_cast<WritingPage *>(d2.findChild<QTextEdit *>());
 QTextCursor cursor(body->document());
 cursor.movePosition(QTextCursor::EndOfBlock);
 cursor.insertText(" renamed");
 QTest::qWait(250);
 first = out2->topLevelItem(0);
 req(first->text(0) == "A renamed" && first->isExpanded() &&
     !first->child(0)->isExpanded() && first->child(1)->isExpanded(), "preserve independent folds on edit");
 for (auto *action : d2.findChildren<QAction *>())
   if (action->text() == "默认展开") action->trigger();
 editor->load(nested, {});
 req(out2->topLevelItem(0)->isExpanded() && out2->topLevelItem(0)->child(0)->isExpanded() &&
     preferences().value("outlineExpanded").toBool(), "restore expanded default");
 auto *split=d2.findChild<QSplitter*>("outlineSplit");
 split->setSizes({225,500});
 app.processEvents();
  verifyEdge(d2);
  const auto wrapped = QString("wrapped text ").repeated(50);
  editor->load("# First\n\n" + (wrapped + "\n\n").repeated(15) + "## " + wrapped + "\n\n# Last", {});
  app.processEvents();
  out2->itemActivated(out2->topLevelItem(1), 0);
  req(body->textCursor().selectedText() == "Last" && atTop(body), "last heading at top");
  out2->itemClicked(out2->topLevelItem(0)->child(0), 0);
  req(atTop(body), "wrapped heading starts at top");
  editor->showSource(true);
  app.processEvents();
  out2->itemActivated(out2->topLevelItem(1), 0);
  req(source->textCursor().selectedText() == "# Last" && atTop(source), "last source heading at top");
  out2->itemClicked(out2->topLevelItem(0)->child(0), 0);
  req(atTop(source), "wrapped source heading starts at top");
  QString sections;
  for (int i = 0; i < 60; ++i)
    sections += QString("# Section %1\n\n## Same\n\n").arg(i) + QString("paragraph\n\n").repeated(8);
  auto scroll = [&](auto *view, bool raw) {
    editor->showSource(raw);
    editor->load(sections, {});
    app.processEvents();
    auto *firstSection = out2->topLevelItem(0);
    auto *lastSection = out2->topLevelItem(59);
    auto *target = lastSection->child(0);
    out2->setCurrentItem(firstSection);
    out2->itemClicked(firstSection, 0);
    const auto before = view->textCursor();
    const auto heading = target->data(0, Qt::UserRole).value<QTextCursor>();
    const auto block = heading.block().next().next();
    auto *bar = view->verticalScrollBar();
    // An offscreen paragraph has no passive cursor rectangle.
    auto *body = dynamic_cast<WritingPage *>(view);
    if (body && body->viewpoint().windowed())
      body->alignToViewportTop(QTextCursor(block), 0);
    else
      view->viewpoint().scrollTo(raw ? block.firstLineNumber() : bar->value() + view->cursorRect(QTextCursor(block)).top());
    req(QTest::qWaitFor([&] {
      return out2->currentItem() == target && target->isSelected() &&
             out2->viewport()->rect().intersects(out2->visualItemRect(target));
    }), "scroll selects and reveals the current section");
    req(view->textCursor().position() == before.position() && view->textCursor().anchor() == before.anchor(),
        "following scroll preserves editor selection");
    lastSection->setExpanded(false);
    view->viewpoint().scrollTo(0);
    req(QTest::qWaitFor([&] { return out2->currentItem() == firstSection; }), "scroll back to first section");
    view->viewpoint().scrollTo(bar->maximum());
    req(QTest::qWaitFor([&] { return out2->currentItem() == lastSection && !lastSection->isExpanded(); }),
        "follow collapsed section without expanding it");
    lastSection->setExpanded(true);
    req(QTest::qWaitFor([&] { return out2->currentItem() == target; }), "expand reveals current subsection");
  };
  scroll(body, false);
  scroll(source, true);
 std::cerr<<"ok\n";return 0;
}
} // namespace outline_pane_probe
