#include "tests/probe.h"
#include "tests/testfonts.h"

namespace heading_image_probe {
static void check(bool ok, const char *why) {
  if (!ok) {
    fprintf(stderr, "FAIL %s\n", why);
    std::exit(1);
  }
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir dir;
  dataDirectory() = dir.path();
  TestFonts().apply();
  QImage image(201, 214, QImage::Format_RGB32);
  image.fill(Qt::cyan);
  const auto path = Formatting::saveAsset(image, QUrl::fromLocalFile(dir.path() + "/"));
  const auto picture = "![|201x214](" + path + ")";
  const QString url = "https://example.org/reference";
  const QString citation = "[[15]](" + url + ")";
  const auto text =
      "示<span style=\"font-family:inherit;font-size:12pt\">例标题文字说明， "
      "</span>" +
      citation +
      " 正文引用说明。\n\n"
      "## 成<span style=\"font-family:Linux Libertine\">因</span>" +
      picture + "\n\n\n后续正文段落内容。";
  Editor editor;
  editor.resize(1000, 700);
  editor.setAssetDirectory(dir.path());
  editor.show();
  auto *page = dynamic_cast<WritingPage *>(editor.findChild<QTextEdit *>());
  auto verify = [&] {
    app.processEvents();
    auto *doc = page->document();
    const auto heading = doc->find("成因").block();
    check(heading.isValid() && heading.blockFormat().headingLevel() == 2 &&
              heading.text() == "成因",
          "picture below heading");
    const auto first = doc->find("成").charFormat(), last = doc->find("因").charFormat();
    check(first.fontPointSize() > doc->defaultFont().pointSizeF() &&
              qAbs(first.fontPointSize() - last.fontPointSize()) < 0.01 &&
              last.fontWeight() >= QFont::Bold,
          "styled part inherits heading size and weight");
    auto illustration = heading.next();
    check(illustration.text() == QString(QChar::ObjectReplacementCharacter) &&
              !illustration.blockFormat().headingLevel() &&
              illustration.next().text().startsWith("后续"),
          "one picture between heading and prose");
    const auto img = illustration.begin().fragment().charFormat().toImageFormat();
    check(img.name() == path && img.width() == 201 && img.height() == 214,
          "image resource and dimensions");
    const auto label = doc->find("[15]");
    check(!label.isNull() && label.charFormat().anchorHref() == url &&
              !doc->toPlainText().contains("https:"),
          "bracketed citation with no visible URL");
    const auto shot = page->viewport()->grab().toImage();
    const auto top = page->cursorRect(QTextCursor(illustration)).topLeft();
    check(page->cursorRect(QTextCursor(heading)).bottom() < top.y() &&
              page->cursorRect(QTextCursor(illustration.next())).top() >= top.y() + 214 &&
              shot.pixelColor(top + QPoint(100, 107)) == Qt::cyan,
          "paint below heading and above body");
  };
  const auto separate = "[[](" + url + ") [15](" + url + ") []](" + url + ")";
  editor.load(separate, {});
  check(editor.currentMarkdown() == separate && page->toPlainText() != "[15]",
        "opening does not combine separate citation links");
  editor.load(text, {});
  verify();
  const auto saved = Markdown::write(page->document());
  const auto rich = RichDocument::write(page->document());
  check(saved.count(url) == 1 && saved.contains("[[15]](" + url + ")") &&
            saved.contains("\n\n" + picture) && !saved.contains("font-family:inherit"),
        "stable Markdown");
  editor.load(saved, {});
  verify();
  editor.load(saved, rich);
  verify();
  editor.load("", {});
  app.clipboard()->setText(text);
  page->pasteRich();
  verify();
  page->undoWithCursor();
  check(page->document()->isEmpty(), "one undo removes entire paste");
  editor.load("## 标题![|16x16](" + path + ")\n\n`" + citation + "`\n\n```\n" + citation + "\n```",
              {});
  check(page->document()->begin().text().endsWith(QChar::ObjectReplacementCharacter) &&
            page->toPlainText().count(citation) == 2,
        "inline icon and code stay literal");
  return 0;
}
} // namespace heading_image_probe
