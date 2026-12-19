#include "tests/probe.h"
#include <QtTest/QTest>
#include <iostream>

namespace untitled_probe {
static void check(bool ok, const char *reason) {
  if (!ok) {
    std::cerr << "FAIL " << reason << '\n';
    std::exit(1);
  }
}

int run(int argc, char **argv) {
  QApplication::setAttribute(Qt::AA_DontUseNativeDialogs);
  QApplication app(argc, argv);
  QTemporaryDir root;
  dataDirectory() = root.filePath("store");
  check(QDir().mkpath(dataDirectory()), "data directory");
  QTimer::singleShot(10000, &app, [] {
    if (auto *modal = QApplication::activeModalWidget())
      std::cerr << "modal: " << modal->windowTitle().toStdString() << '\n';
    check(false, "unexpected modal");
  });
  preferences().setValue("autoSave", true);
  NotebookWindow notebook(dataDirectory());
  check(notebook.start(), "startup");
  notebook.show();
  app.processEvents();
  auto trigger = [&](const QString &name) {
    for (auto *action : notebook.findChildren<QAction *>())
      if (action->text() == name) {
        action->trigger();
        app.processEvents();
        return;
      }
    check(false, "action missing");
  };
  trigger("新建 Markdown");
  auto *page = dynamic_cast<WritingPage *>(notebook.findChild<QTextEdit *>());
  check(notebook.windowTitle().startsWith("未命名 -") && page && page->toPlainText().isEmpty(),
        "untitled without file prompt");
  const QString draft = page->document()->baseUrl().toLocalFile();
  const auto path = root.filePath("测试 文档.md");
  auto prompt = [&](bool cancel, bool conflict = false) {
    QTimer::singleShot(0, &notebook, [&, cancel, conflict] {
      auto *dialog = qobject_cast<QFileDialog *>(app.activeModalWidget());
      check(dialog && dialog->acceptMode() == QFileDialog::AcceptSave, "first save asks location");
      if (cancel) {
        dialog->reject();
        return;
      }
      dialog->findChild<QLineEdit *>("fileNameEdit")->setText(path.chopped(3));
      QMetaObject::invokeMethod(dialog, "accept");
      if (conflict)
        QTimer::singleShot(0, &notebook, [&] {
          auto *box = qobject_cast<QMessageBox *>(app.activeModalWidget());
          check(box && box->windowTitle() == "保存失败", "asset conflict reported");
          box->accept();
        });
    });
    trigger("保存");
  };
  prompt(true);
  check(!notebook.windowTitle().contains('*'), "cancel on empty draft");
  page->insertPlainText("正文");
  QImage image(36, 18, QImage::Format_RGB32);
  image.fill(Qt::cyan);
  app.clipboard()->setImage(image);
  QTest::keyClick(page, Qt::Key_V, Qt::ControlModifier);
  prompt(true);
  check(notebook.windowTitle().contains("未命名*") && page->toPlainText().contains("正文") &&
            !QFileInfo::exists(path), "cancel keeps dirty draft");
  QTimer::singleShot(0, &notebook, [&] {
    auto *box = qobject_cast<QMessageBox *>(app.activeModalWidget());
    check(box && box->windowTitle().contains("未保存"), "dirty draft prompts on close");
    for (auto *b : box->buttons())
      if (b->text() == "取消") {
        b->click();
        return;
      }
  });
  check(!notebook.close(), "cancel close");
  const QDir draftAssets(QDir(draft).filePath("assets"));
  const auto name = draftAssets.entryList({"*.png"}, QDir::Files).value(0);
  check(!name.isEmpty() && root.isValid() && QDir(root.path()).mkdir("assets"), "draft asset");
  page->imageFiles.watch(draftAssets.filePath(name));
  QFile occupied(root.filePath("assets/" + name));
  check(occupied.open(QIODevice::WriteOnly) && occupied.write("other") == 5, "conflicting asset");
  occupied.close();
  prompt(false, true);
  check(notebook.windowTitle().contains("未命名*") && !QFileInfo::exists(path) &&
            draftAssets.exists(name) && occupied.open(QIODevice::ReadOnly) &&
            occupied.readAll() == "other", "failed save preserves both originals");
  occupied.close();
  check(occupied.remove(), "resolve conflict");
  prompt(false);
  QFile file(path);
  check(file.open(QIODevice::ReadOnly) && notebook.windowTitle().startsWith("测试 文档.md -"),
        "first save sets name and default suffix");
  const auto body = QString::fromUtf8(file.readAll());
  file.close();
  const auto ref = QRegularExpression(R"(assets/[0-9a-f]+\.png)").match(body).captured();
  check(body.contains("正文") && !ref.isEmpty() &&
            QImage(root.filePath(ref)).convertToFormat(image.format()) == image &&
            page->imageFiles.wasOpened(root.filePath(ref)) &&
            !QDir(draft).exists(), "draft images relocated");
  page->moveCursor(QTextCursor::End);
  page->insertPlainText("more");
  trigger("保存");
  check(file.open(QIODevice::ReadOnly) && file.readAll().contains("more"), "save reuses target");
  file.close();
  trigger("新建 Markdown");
  check(notebook.windowTitle().startsWith("未命名 -") && page->toPlainText().isEmpty(),
        "next document is a new clean draft");
  check(notebook.close(), "clean draft closes without prompt");
  NotebookWindow reopened(dataDirectory(), path);
  check(reopened.start(), "reopen saved draft");
  auto *view = dynamic_cast<WritingPage *>(reopened.findChild<QTextEdit *>());
  check(view && view->toPlainText().contains("more") &&
            view->toPlainText().contains(QChar::ObjectReplacementCharacter), "saved draft content");
  return 0;
}
} // namespace untitled_probe
