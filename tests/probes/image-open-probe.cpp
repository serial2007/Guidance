#include "tests/probe.h"
#include <QtTest/QTest>
#include <iostream>
#ifdef Q_OS_WIN
#include <qt_windows.h>
#endif

namespace image_open_probe {
static void check(bool ok, const char *reason) {
  if (!ok) {
    std::cerr << "FAIL " << reason << '\n';
    std::exit(1);
  }
}

static QImage picture(QColor color) {
  QImage image(80, 40, QImage::Format_RGB32);
  image.fill(color);
  image.setPixelColor(3, 7, Qt::yellow);
  return image;
}

static bool same(const QImage &a, const QImage &b) {
  return a.convertToFormat(QImage::Format_RGB32) == b.convertToFormat(QImage::Format_RGB32);
}

static void replace(const QString &path, const QImage &image) {
  QSaveFile file(path);
  check(file.open(QIODevice::WriteOnly) && image.save(&file, "PNG") && file.commit(),
        "external editor can atomically replace original");
}

static QTextCursor selected(QTextDocument *doc, int pos) {
  QTextCursor c(doc);
  c.setPosition(pos);
  c.setPosition(pos + 1, QTextCursor::KeepAnchor);
  return c;
}

int run(int argc, char **argv) {
  QCoreApplication::setAttribute(Qt::AA_DontUseNativeDialogs);
  QApplication app(argc, argv);
  if (app.arguments().size() == 2) {
    const auto path = app.arguments().at(1);
#ifdef Q_OS_WIN
    HANDLE exclusive = CreateFileW(reinterpret_cast<LPCWSTR>(path.utf16()),
                                   GENERIC_READ | GENERIC_WRITE | DELETE, 0,
                                   nullptr, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, nullptr);
    check(exclusive != INVALID_HANDLE_VALUE, "Windows exclusive read/write/delete");
    CloseHandle(exclusive);
#endif
    check(same(QImage(path), picture(Qt::red)), "opened original, not rotated preview");
    replace(path, picture(Qt::blue));
    return 0;
  }
  QTemporaryDir data;
  QTimer::singleShot(15000, &app, [] {
    auto *modal = QApplication::activeModalWidget();
    if (modal)
      std::cerr << "modal: " << modal->windowTitle().toStdString() << '\n';
    check(false, "open-with timed out");
  });
  check(data.isValid(), "temporary directory");
  dataDirectory() = data.filePath("中文 素材");
  WritingPage page;
  Formatting formatting(&page, page.imageFiles);
  page.resize(640, 410);
  page.show();
  auto *doc = page.document();
  const auto base = doc->baseUrl();
  const auto red = picture(Qt::red);
  auto checkLayout = [](QDialog *dialog, bool editing) {
    auto *form = qobject_cast<QFormLayout *>(dialog->layout());
    check(form && form->rowCount() >= 5, "picture properties form");
    auto *label = form->itemAt(0, QFormLayout::LabelRole)->widget();
    auto *alt = form->itemAt(0, QFormLayout::FieldRole)->widget();
    check(label->isVisible() && alt->isVisible(), "alternative text row visible");
    int downloads = 0;
    for (auto *button : dialog->findChildren<QPushButton *>()) {
      if (!button->isVisible())
        continue;
      const QRect box(button->mapTo(dialog,QPoint()),button->size());
      check(!box.intersects(label->geometry()) && !box.intersects(alt->geometry()),
            "picture actions leave alternative text unobstructed");
      downloads += button->text() == "下载图片";
    }
    check(downloads == int(editing), "download only when editing");
    const auto dir = qEnvironmentVariable("GUIDANCE_GRID_SHOTS");
    if (!dir.isEmpty())
      dialog->grab().save(QDir(dir).filePath(editing ? "edit-picture.png" : "insert-picture.png"));
  };
  QTimer::singleShot(0, &page, [&] {
    auto *dialog = qobject_cast<QDialog *>(app.activeModalWidget());
    check(dialog && dialog->windowTitle() == "插入图片", "insert picture dialog");
    checkLayout(dialog, false);
    dialog->reject();
  });
  formatting.picture(red);
  check(doc->isEmpty(), "cancel insertion leaves document alone");
  const auto ref = Formatting::saveAsset(red, base);
  const auto path = ImageFiles::localPath(base, ref);
  const QTransform rotation = QTransform().rotate(90);
  const auto preview = Formatting::saveAsset(red.transformed(rotation), base);
  check(!ref.isEmpty() && !preview.isEmpty(), "save assets");
  QTextImageFormat normal;
  normal.setName(ref);
  normal.setWidth(80);
  normal.setHeight(40);
  auto rotated = normal;
  rotated.setName(preview);
  rotated.setProperty(ImageMeta::Original, ref);
  rotated.setProperty(ImageMeta::Rotation, 90.);
  rotated.setWidth(40);
  rotated.setHeight(80);
  {
    Editor editor;
    editor.setAssetDirectory(base.toLocalFile());
    editor.resize(940, 600);
    editor.load("", {});
    editor.show();
    auto *body = dynamic_cast<WritingPage *>(editor.findChild<QTextEdit *>());
    check(body, "writing page");
    QTextCursor cursor(body->document());
    cursor.insertImage(normal);
    cursor.insertImage(rotated);
    body->reflowLayout();
    app.processEvents();
    auto center = [&](int index) {
      auto c = selected(body->document(), index);
      auto left = c;
      left.setPosition(index);
      return (body->cursorRect(left).center() + body->cursorRect(c).center()) / 2;
    };
    QTextBrowser receiver;
    QList<QUrl> opened;
    QObject::connect(&receiver, &QTextBrowser::anchorClicked, [&](const QUrl &url) { opened << url; });
    QDesktopServices::setUrlHandler("file", &receiver, "anchorClicked");
#ifdef Q_OS_LINUX
    // Exercise Qt fallback without launching anything on the host desktop.
    QTemporaryDir tools;
    check(tools.isValid(), "isolated launcher directory");
    const auto savedPath = qgetenv("PATH");
    qputenv("PATH", tools.path().toLocal8Bit());
#endif
    QTimer modal;
    QObject::connect(&modal, &QTimer::timeout, [&] {
      check(!app.activeModalWidget(), "double click must not open the properties dialog");
    });
    modal.start(50);
    QTest::mouseClick(body->viewport(), Qt::LeftButton, {}, center(1));
    check(opened.isEmpty(), "single click only selects picture");
    QTest::mouseDClick(body->viewport(), Qt::LeftButton, {}, center(1));
    check(opened == QList<QUrl>{QUrl::fromLocalFile(path)} && body->imageFiles.wasOpened(path),
          "double click opens original once and watches for edits");
    editor.setReadOnly(true);
    QTest::mouseDClick(body->viewport(), Qt::LeftButton, {}, center(0));
    check(opened.size() == 2 && opened.last() == QUrl::fromLocalFile(path), "read-only image can be viewed");
    QTest::mouseDClick(body->viewport(), Qt::LeftButton, Qt::ShiftModifier, center(1));
    QTest::mouseDClick(body->viewport(), Qt::LeftButton, {}, center(1) + QPoint(80, 0));
    check(opened.size() == 2, "modifiers and whitespace do not open images");
#ifdef Q_OS_LINUX
    QFile launcher(tools.filePath("xdg-open"));
    check(launcher.open(QIODevice::WriteOnly), "create default image launcher");
    launcher.write("#!/bin/sh\nprintf '%s\\n' \"$#\" \"$1\" >> \"$0.log\"\n");
    launcher.close();
    check(launcher.setPermissions(QFile::ReadOwner | QFile::WriteOwner | QFile::ExeOwner), "launcher permissions");
    const auto invoked = [&] {
      QFile log(launcher.fileName() + ".log");
      return log.open(QIODevice::ReadOnly) ? log.readAll() : QByteArray();
    };
    QByteArray expected;
    for (bool readOnly : {false, true}) {
      editor.setReadOnly(readOnly);
      QTest::mouseDClick(body->viewport(), Qt::LeftButton, {}, center(1));
      expected += "1\n" + QFile::encodeName(path) + "\n";
      check(QTest::qWaitFor([&] { return invoked() == expected; }) && opened.size() == 2,
            "every double click uses the desktop default once, passing the original as one argument");
    }
    qputenv("PATH", savedPath);
#endif
    QDesktopServices::unsetUrlHandler("file");
  }
  QTextCursor insert(doc);
  insert.insertImage(normal);
  insert.insertImage(rotated);
  page.reflowLayout();
  app.processEvents();
  auto cached = [&] {
    return doc->resource(QTextDocument::ImageResource, QUrl(ref)).value<QImage>();
  };
  auto updated = [&](QColor color) {
    const auto image = picture(color);
    const auto cf = selected(doc, 1).charFormat();
    return same(cached(), image) && same(page.imageForFormat(cf), image.transformed(rotation)) &&
           cf.stringProperty(ImageMeta::Original) == ref && cf.doubleProperty(ImageMeta::Rotation) == 90.;
  };
  check(updated(Qt::red), "prime both caches");
  QTimer::singleShot(0, &page, [&] {
    auto *dialog = qobject_cast<QDialog *>(app.activeModalWidget());
    check(dialog && dialog->windowTitle() == "编辑图片", "picture dialog");
    checkLayout(dialog, true);
    QToolButton *open = nullptr;
    for (auto *button : dialog->findChildren<QToolButton *>())
      if (button->text() == "打开方式")
        open = button;
    check(open && open->isEnabled() && open->menu(), "Open With available");
    QTimer::singleShot(50, dialog, [&] {
      auto *choose = qobject_cast<QFileDialog *>(app.activeModalWidget());
      check(choose, "choose program");
      auto *name = choose->findChild<QLineEdit *>("fileNameEdit");
      check(name, "file name field");
      name->setText(app.applicationFilePath());
      QMetaObject::invokeMethod(choose, "accept");
    });
    open->menu()->actions().last()->trigger();
    check(QTest::qWaitFor([&] { return updated(Qt::blue); }, 8000),
          "external process edited original while dialog was open");
    dialog->reject();
  });
  formatting.picture({}, selected(doc, 1));
  check(updated(Qt::blue), "cancel dialog does not undo an external save");
  check(same(QImage(ImageFiles::localPath(base, preview)), red.transformed(rotation)),
        "shared preview not overwritten");
  const auto pasted = Formatting::saveAsset(red, base);
  check(pasted != ref && Formatting::saveAsset(red, base) == pasted &&
            same(QImage(ImageFiles::localPath(base, pasted)), red) && same(QImage(path), picture(Qt::blue)),
        "editing a hashed asset does not break paste or deduplication");
  {
    QFile truncated(path);
    check(truncated.open(QIODevice::WriteOnly | QIODevice::Truncate), "truncate");
    QTest::qWait(500);
    check(updated(Qt::blue), "do not display half-written file");
  }
  check(picture(Qt::green).save(path), "in-place save");
  check(QTest::qWaitFor([&] { return updated(Qt::green); }), "refresh after dialog closed");
  replace(path, picture(Qt::cyan));
  check(QTest::qWaitFor([&] { return updated(Qt::cyan); }), "refresh after another rename");
  page.setTextCursor(selected(doc, 0));
  page.copyRich();
  check(same(app.clipboard()->image(), picture(Qt::cyan)), "copy uses refreshed pixels");
  const auto rich = RichDocument::write(doc);
  auto *fresh = new QTextDocument;
  fresh->setBaseUrl(base);
  check(RichDocument::read(fresh, rich), "reopen");
  page.adoptDocument(fresh);
  doc = fresh;
  check(updated(Qt::cyan), "reopened rotated and normal image");
  replace(path, picture(Qt::magenta));
  check(QTest::qWaitFor([&] { return updated(Qt::magenta); }), "watch restored after reload");
  return 0;
}
} // namespace image_open_probe
