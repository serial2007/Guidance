#include "tests/probe.h"
#include "tests/testfonts.h"
#include <QtTest/QTest>

namespace render_inheritance_probe {
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.path();
  initializePreferences(preferences());
  const TestFonts fonts;
  fonts.apply();
  preferences().setValue("fontSize", 12);
  preferences().setValue("bodyZoomFactor", 2.);
  preferences().setValue("paragraph/global", QVariantList{0, 0, 0, 0, 18, 125});
  preferences().setValue("pureMarkdown", false);
  NotebookWindow window(root.path());
  if (!window.start())
    return 1;
  window.resize(1500, 900);
  window.show();
  app.processEvents();
  auto *page = dynamic_cast<WritingPage *>(window.findChild<QTextEdit *>());
  Editor *editor = nullptr;
  Office *office = nullptr;
  for (auto *widget : QApplication::allWidgets()) {
    if (auto *e = dynamic_cast<Editor *>(widget)) editor = e;
    if (auto *o = dynamic_cast<Office *>(widget)) office = o;
  }
  auto *spacing = window.findChild<QComboBox *>("lineSpacingPercent");
  if (!page || !office || !editor || !spacing)
    qFatal("missing editor controls");
  auto trigger = [&](const QString &name) {
    for (auto *a : window.findChildren<QAction *>())
      if (a->text() == name && a->isEnabled()) {
        a->trigger();
        app.processEvents();
        return;
      }
    qFatal("missing action %s", qPrintable(name));
  };
  editor->setPureMarkdownMode(false);
  const QStringList rows{"割に　利口", "利口な立ち回って課長になる", "バック　メンバー",
                         "命令　登山（とざん）　面皰（にきび）", "バク", "cっっdf", "ｄｓっｄ", "っっっｄ"};
  auto checkGrid = [&](int percent) {
    auto *doc = page->document();
    if (doc->blockCount() != rows.size() || page->toPlainText() != rows.join('\n'))
      qFatal("paragraph transitions altered the committed text");
    qreal previous = 0;
    int pitch = 0;
    for (auto b = doc->begin(); b.isValid(); b = b.next()) {
      doc->documentLayout()->blockBoundingRect(b);
      const auto line = b.layout()->lineAt(0);
      const auto y = b.layout()->position().y() + line.y() + line.ascent();
      const auto f = b.blockFormat();
      if (b.textList() || b.layout()->lineCount() != 1 || f.topMargin() || f.bottomMargin() != 18 ||
          LayoutMeta::logicalSpacing(f).lineHeight() != percent ||
          (pitch && qAbs(y - previous - pitch) > 0.1))
        qFatal("line %d at %d%%: pitch %g, expected %d, margins %g/%g", b.blockNumber(),
               percent, y - previous, pitch, f.topMargin(), f.bottomMargin());
      previous = y;
      pitch = LayoutMeta::bodyStep(b) + 18;
    }
  };
  for (const auto &family : {QString(), QStringLiteral("Yu Mincho")}) {
    editor->load({}, {});
    if (!family.isEmpty()) {
      QTextCharFormat f;
      f.setFontFamilies({QFontDatabase::hasFamily(family) ? family : fonts.primary});
      page->setCurrentCharFormat(f);
    }
    for (int i = 0; i < rows.size(); ++i) {
      if (i)
        QTest::keyClick(page, Qt::Key_Return);
      QInputMethodEvent preedit("かな", {{QInputMethodEvent::Cursor, 2, 1, {}}});
      QApplication::sendEvent(page, &preedit);
      QInputMethodEvent commit;
      commit.setCommitString(rows[i]);
      QApplication::sendEvent(page, &commit);
      app.processEvents();
    }
    checkGrid(125);
    for (const auto *list : {"无序列表", "有序列表"}) {
      for (auto range : {QPair{0, 4}, QPair{2, 6}, QPair{4, 8}}) {
        auto *doc = page->document();
        auto select = [&] {
          QTextCursor c(doc->findBlockByNumber(range.second - 1));
          c.movePosition(QTextCursor::EndOfBlock);
          c.setPosition(doc->findBlockByNumber(range.first).position(), QTextCursor::KeepAnchor);
          page->setTextCursor(c);
        };
        select();
        trigger(list);
        if (!doc->findBlockByNumber(range.first).textList())
          qFatal("expected actual list conversion");
        select();
        trigger(list);
        checkGrid(125);
        for (int percent : {70, 150, 125}) {
          page->selectAll();
          spacing->setEditText(QString::number(percent) + "%");
          QTest::keyClick(spacing->lineEdit(), Qt::Key_Return);
          app.processEvents();
          checkGrid(percent);
        }
        if (editor->currentMarkdown().contains("margin-"))
          qFatal("display margins leaked into Markdown");
      }
    }
  }

  // Two blocks can have identical Qt metrics for different reasons.
  // Verify both directions: arbitrary unowned metrics must not stick and
  // explicit values matching the current defaults must not start scaling.
  for (const int percent : {100, 115, 125, 150, 173}) {
    preferences().remove("paragraph/global");
    office->paragraphDefaultsChanged();
    const auto gap = Markdown::paragraphGap(page->document());
    const auto tag = QString("<span data-guidance-block style=\"margin-bottom:%1px;line-height:%2%\"></span>")
                         .arg(gap).arg(percent);
    const QString text = tag + "fixed\nfree\nlast";
    editor->load(text, {});
    auto *d = page->document();
    const auto fixed = d->begin(), free = fixed.next();
    auto previous = LayoutMeta::logicalSpacing(free.blockFormat());
    previous.setLineHeight(percent, QTextBlockFormat::ProportionalHeight);
    previous.setBottomMargin(gap + 7);
    QTextCursor(free).setBlockFormat(previous);
    auto verify = [&](int height, int after) {
      const auto local = LayoutMeta::logicalSpacing(fixed.blockFormat());
      const auto automatic = LayoutMeta::logicalSpacing(free.blockFormat());
      if (local.lineHeight() != percent || local.bottomMargin() != gap ||
          automatic.lineHeight() != height || automatic.bottomMargin() != after ||
          Markdown::paragraphStyle(fixed) != tag || !Markdown::paragraphStyle(free).isEmpty())
        qFatal("spacing provenance lost at %d%%: fixed %g/%g, inherited %g/%g", percent,
               local.lineHeight(), local.bottomMargin(), automatic.lineHeight(), automatic.bottomMargin());
    };
    page->reflowLayout();
    verify(125, gap);
    preferences().setValue("paragraph/global", QVariantList{0, 0, 0, 0, gap, percent});
    office->paragraphDefaultsChanged();
    verify(percent, gap);
    preferences().setValue("paragraph/global", QVariantList{0, 0, 0, 0, 0, 137});
    office->paragraphDefaultsChanged();
    verify(137, 0);
    preferences().remove("paragraph/global");
    office->paragraphDefaultsChanged();
    trigger("放大");
    verify(125, Markdown::paragraphGap(d));
    trigger("缩小");
    verify(125, gap);
  }

  // Exercise all subsets, with explicit zero and values equal to defaults.
  const QStringList names{"margin-left", "margin-right", "text-indent", "margin-top", "margin-bottom"};
  const QList<int> local{0, 12, -3, 0, 18};
  QStringList source;
  for (int mask = 0; mask < 32; ++mask) {
    QStringList css{"text-align:left"};
    for (int i = 0; i < names.size(); ++i)
      if (mask & (1 << i))
        css << names[i] + ":" + QString::number(local[i]) + "px";
    if (mask % 2)
      css << "line-height:70%";
    source << QString("<span data-guidance-block style=\"%1\"></span>row%2").arg(css.join(';')).arg(mask);
  }
  const auto markdown = source.join('\n');
  editor->load(markdown, {});
  for (const auto &preset : {QVariantList{3, 12, 5, 4, 18, 125}, QVariantList{11, 0, 0, 7, 1, 160}}) {
    preferences().setValue("paragraph/global", preset);
    office->paragraphDefaultsChanged();
    auto verify = [&] {
      auto *doc = page->document();
      if (doc->blockCount() != source.size())
        qFatal("lost partial CSS paragraphs");
      for (auto b = doc->begin(); b.isValid(); b = b.next()) {
        const int mask = b.blockNumber();
        auto f = LayoutMeta::logicalSpacing(b.blockFormat());
        const qreal values[] = {LayoutMeta::baseLeft(f), LayoutMeta::baseRight(f), f.textIndent(),
                                f.topMargin(), f.bottomMargin()};
        for (int i = 0; i < names.size(); ++i) {
          const int expected = mask & (1 << i) ? local[i] : preset[i].toInt();
          if (values[i] != expected)
            qFatal("mask %d %s got %g expected %d", mask, qPrintable(names[i]), values[i], expected);
        }
        if (f.alignment() != Qt::AlignLeft || f.lineHeight() != (mask % 2 ? 70 : preset.last().toInt()) ||
            Markdown::paragraphStyle(b) + b.text() != source[mask])
          qFatal("paragraph style drift: %s", qPrintable(Markdown::paragraphStyle(b)));
      }
      if (editor->currentMarkdown() != markdown)
        qFatal("defaults changed source");
    };
    verify();
    trigger("放大");
    verify();
    trigger("缩小");
    editor->showSource(true);
    editor->showSource(false);
    verify();
    editor->load(markdown, RichDocument::write(page->document()));
    verify();
    editor->load(markdown, {});
    verify();
  }
  // A matching default and an explicit value look identical when closed.
  // Focusing or unfolding the control must reveal which one will change.
  auto *family = window.findChild<QComboBox *>("fontFamily");
  auto *size = window.findChild<QComboBox *>("fontSize");
  auto inspect = [&](QComboBox *box, const QString &shown, bool inherited) {
    const auto before = editor->currentMarkdown();
    const auto selection = page->textCursor();
    const auto choice = inherited ? QStringLiteral("<默认>") : shown;
    auto expect = [&](const char *stage, const QString &value) {
      app.processEvents();
      if (box->currentText() != value)
        qFatal("%s %s: expected %s got %s", qPrintable(box->objectName()), stage,
               qPrintable(value), qPrintable(box->currentText()));
    };
    page->setFocus();
    editor->refreshContext();
    expect("closed", shown);
    QTest::mouseClick(box->lineEdit(), Qt::LeftButton);
    expect("focused", choice);
    page->setFocus();
    expect("blurred", shown);
    box->showPopup();
    expect("popup", choice);
    if (inherited && box->view()->currentIndex().row() != 0)
      qFatal("inherited control did not open on the default option");
    QTest::keyClick(box->view(), Qt::Key_Escape);
    expect("cancelled", shown);
    if (editor->currentMarkdown() != before || selection.anchor() != page->textCursor().anchor() ||
        selection.position() != page->textCursor().position())
      qFatal("opening the control committed an edit or changed the selection");
  };
  const QString same = QString("<span data-guidance-block style=\"line-height:160%\"></span>"
                               "<span style=\"font-family:%1;font-size:12pt\">fixed</span>\nplain").arg(fonts.latin);
  editor->load(same, {});
  for (bool inherited : {true, false}) {
    page->setTextCursor(page->document()->find(inherited ? "plain" : "fixed"));
    inspect(family, fonts.latin, inherited);
    inspect(size, "12", inherited);
    inspect(spacing, "160%", inherited);
  }
  if (page->history.canUndo() || editor->currentMarkdown() != same)
    qFatal("format controls changed clean history");

  const QString mixed = "## heading $t$ $u$\n\nplain **heavy** `mono` `中文` [link](a.md) $x$ $y$ "
                        "<span style=\"font-size:12pt\">pinned</span>\n\n- item\n\n> quote\n\n"
                        "| head |\n|---|\n| cell |\n\n```txt\ncode\n```\n\n<!--guidance-formulas:[12,0,12]-->";
  editor->load(mixed, {});
  for (int points : {12, 16, 12}) {
    preferences().setValue("fontSize", points);
    office->fontDefaultsChanged();
    app.processEvents();
    auto *doc = page->document();
    const auto zoom = ZoomMeta::factor(doc);
    for (const auto *word : {"plain", "heavy", "mono", "中文", "link", "pinned", "item", "quote", "cell", "code", "heading"}) {
      const auto hit = doc->find(word);
      const auto f = hit.charFormat();
      const auto expected = QString(word) == "pinned" ? 12. : points * guidanceHeadingScale(hit.blockFormat().headingLevel());
      const double actual = f.hasProperty(MonoMeta::BasePointSize) ? f.doubleProperty(MonoMeta::BasePointSize) :
                            f.font().resolve(doc->defaultFont()).pointSizeF() / zoom;
      if (hit.isNull() || qAbs(actual - expected) > 0.01)
        qFatal("%s inherited %g instead of %g", word, actual, expected);
    }
    int formulas = 0;
    for (auto b = doc->begin(); b.isValid(); b = b.next())
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto f = it.fragment().charFormat();
        if (!FormulaMeta::isFormula(f))
          continue;
        const auto name = f.stringProperty(FormulaMeta::Source);
        const bool inherit = name == "u" || name == "y";
        const auto expected = inherit ? points * guidanceHeadingScale(b.blockFormat().headingLevel()) : 12.;
        if (qAbs(f.doubleProperty(FormulaMeta::FontSize) - expected) > 0.01 ||
            f.boolProperty(FontMeta::AutoSize) != inherit)
          qFatal("formula %s lost size ownership", qPrintable(name));
        ++formulas;
      }
    if (formulas != 4 || editor->currentMarkdown() != mixed)
      qFatal("font settings modified source or lost formulas");
  }
  return 0;
}
} // namespace render_inheritance_probe
