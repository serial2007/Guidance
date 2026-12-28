#include "document/edit.h"
#include "storage/appcache.h"
#include <QApplication>
#include "storage/durability.h"
#include "storage/mdstore.h"

namespace durability_probe {
using namespace MdStore;

static void check(bool ok, const QString &message) {
  if (!ok)
    qFatal("durability: %s", qPrintable(message));
}

static QByteArray bytes(const QString &path) {
  QByteArray result;
  check(readBytes(path, result), path);
  return result;
}

static void legacyEndings() {
  const auto rich = QStringLiteral("<html><body><b>original</b></body></html>\n<!--Guidance:W10=-->");
  const auto extra = QStringLiteral("<html><body><p><b>original</b></p>"
                                    "<p style=\"-qt-paragraph-type:empty;\"><br /></p></body></html>\n<!--Guidance:W10=-->");
  for (const auto ending : {u"", u"\n", u"\r", u"\r\n", u"\n\n", u"\r\n\n\r\r\n"}) {
    const auto suffix = QString::fromUtf16(ending);
    const auto expected = QStringLiteral("**original**") + suffix;
    for (const auto &style : {rich, extra}) {
      auto body = QStringLiteral("original") + suffix;
      QString error;
      check(mergeLegacy(body, style, error), error);
      check(body == expected, "legacy merge changed the physical newline suffix");
      check(mergeLegacy(body, style, error) && body == expected, "legacy merge changed a second time");
    }
  }
  {
    const auto paragraphs = QStringLiteral("<html><body><p><b>original</b></p><p>next</p><p>last</p>"
                                         "</body></html>\n<!--Guidance:W10=-->");
    auto body = QStringLiteral("original\r\n\r\nnext\n\nlast\r\n\n");
    QString error;
    check(mergeLegacy(body, paragraphs, error) && body == "**original**\r\n\r\nnext\n\nlast\r\n\n",
          "legacy merge rewrote mixed physical line endings");
  }
  // Parsing Markdown can discard indentation and spaces at the right edge.
  // A matching visible word alone cannot authorize their removal.
  for (const auto &original : {QStringLiteral(" original\n"), QStringLiteral("original  \r\n"),
                               QStringLiteral("original\t\n"), QStringLiteral("other\n"),
                               QStringLiteral("original\nother\n")}) {
    auto body = original;
    QString error;
    check(!mergeLegacy(body, rich, error) && !error.isEmpty() && body == original,
          "conflicting legacy content was accepted or changed");
  }
}

int run(int argc, char **argv) {
  QApplication app(argc, argv);
  auto encoded = [](const QByteArray &bytes) {
    return SourceEdit::Edit::imported(QString::fromUtf8(bytes)).encode(QStringConverter::Utf8, false).value();
  };
  app.setApplicationName("Guidance-durability-probe");
  QStandardPaths::setTestModeEnabled(true);
  QString error;
  const auto args = app.arguments();
  if (args.size() == 3 && args[1] == "--interrupt") {
    // The parent kills this process after observing the first publication.
    // No fault-injection switches or test hooks are needed in the application.
    const QDir book(args[2]);
    SaveBatch batch;
    batch.setNotebook(book);
    check(batch.stage(book.filePath("one.md"), encoded("during"), error), error);
    check(batch.remove(book.filePath("deleted.md"), std::nullopt, error), error);
    for (int i = 0; i < 500; ++i)
      check(batch.stage(book.filePath(QString::number(i) + ".txt"), encoded("new"), error), error);
    check(batch.commit(error), error);
    return 2;
  }

  legacyEndings();
  QTemporaryDir temp;
  check(temp.isValid(), "create fixture");
  const QDir book(temp.path());
  const auto file = book.filePath("中文 日记.md");
  const auto style = richFile(file);
  const QByteArray original("\xef\xbb\xbf" "original\r\n");
  const auto rich = "<!-- Guidance file version=\"20261220\" sha256=\"" + hash(original) + "\" -->\n" +
                    "<html><body><b>original</b></body></html>\n<!--Guidance:W10=-->";
  auto write = [&](const QString &path, const QByteArray &content) {
    check(writeBytes(path, content, &error), error);
  };
  const auto bookId = AppCache::pathId(book.canonicalPath());
  const auto local = QStandardPaths::writableLocation(QStandardPaths::AppLocalDataLocation);
  QDir storage(QDir(local).filePath("durability/" + bookId));
  check(!local.isEmpty() && !storage.exists(), "isolated test store");
  write(file, original);
  write(style, rich);
  {
    SaveBatch batch;
    batch.setNotebook(book);
    check(batch.remove(style, std::nullopt, error) && batch.commit(error), error);
    const auto versions = history(book, file, error);
    check(versions.size() == 1 && verifyFile(book, file, error), error);
    const auto id = versions.first().toObject()["id"].toString();
    check(!restoreVersion(book, file, id, hash("stale"), {}, error) && !QFile::exists(style),
          "stale restore rejected");
    check(!restoreVersion(book, file, "../one.md", hash(original), {}, error), "unsafe id");
    check(restoreVersion(book, file, id, hash(original), {}, error), error);
    check(bytes(file) == "\xef\xbb\xbf**original**\r\n" && !QFile::exists(style) && verifyFile(book, file, error), error);
    check(history(book, file, error).size() == 2, "restore is itself reversible");
  }
  write(file, "external");
  check(!verifyFile(book, file, error), "drift");
  write(file, original);
  write(style, rich);
  {
    SaveBatch batch;
    batch.setNotebook(book);
    check(batch.stage(file, encoded("edit"), error) && batch.remove(style, std::nullopt, error), error);
    write(style, "external style");
    check(!batch.commit(error) && bytes(file) == original && bytes(style) == "external style",
          "no partial publication on conflict");
    write(style, rich);
  }
  const auto blob = storage.filePath(AppCache::pathId(QFileInfo(file).canonicalFilePath()) +
                                     "/" + QString::fromLatin1(hash(original)));
  check(bytes(blob) == original, "history content");
  write(blob, "corrupt");
  const auto id = history(book, file, error).first().toObject()["id"].toString();
  check(!verifyFile(book, file, error) && !restoreVersion(book, file, id, hash(original), hash(rich), error),
        "damaged history refused");
  check(clearHistory(book, file, error) && !QFile::exists(blob) && history(book, file, error).isEmpty(),
        "erase old data");
  for (int i = 0; i < 22; ++i) {
    SaveBatch batch;
    batch.setNotebook(book);
    check(batch.stage(file, encoded(QByteArray::number(i)), error) &&
          batch.remove(style, std::nullopt, error) && batch.commit(error), error);
  }
  check(history(book, file, error).size() == 20 && verifyFile(book, file, error), "bounded history");
  check(verifyFile(book, file, error, hash("21")) && !verifyFile(book, file, error, hash("20")),
        "cached revision check");
  const auto catalog = QFileInfo(blob).absoluteDir().filePath("catalog");
  write(catalog, "broken");
  check(!verifyFile(book, file, error) && clearHistory(book, file, error) &&
        verifyFile(book, file, error) && bytes(file) == "21", "purge corrupted catalog");

  const auto first = book.filePath("one.md");
  const auto deleted = book.filePath("deleted.md");
  const auto created = book.filePath("0.txt");
  const auto journal = storage.filePath("pending");
  write(first, "before");
  write(deleted, "exists");
  QProcess child;
  child.start(app.applicationFilePath(), {"--interrupt", book.path()});
  check(child.waitForStarted(), child.errorString());
  QDeadlineTimer timeout(30000);
  while (!QFile::exists(created) && !timeout.hasExpired() && child.state() == QProcess::Running)
    QThread::msleep(1);
  child.kill();
  check(child.waitForFinished() && QFile::exists(journal) && bytes(first) == "during" &&
        !QFile::exists(deleted) && QFile::exists(created), "interrupt a real multi-file transaction");
  const auto validJournal = bytes(journal);
  write(journal, validJournal + "corrupt");
  check(!recover(book, error) && bytes(first) == "during", "journal integrity");
  write(journal, validJournal);
  write(created, "external");
  check(!recover(book, error) && bytes(first) == "during" && bytes(created) == "external" &&
        QFile::exists(journal), "external conflict leaves all targets and journal intact");
  write(created, "new");
  {
    auto guard = tryWriteLock(first);
    check(guard && !recover(book, error) && bytes(first) == "during", "active editor lock");
  }
  check(recover(book, error), error);
  check(bytes(first) == "before" && bytes(deleted) == "exists" && !QFile::exists(created) &&
        !QFile::exists(journal) && recover(book, error), "idempotent recovery");
  check(storage.removeRecursively(), "remove isolated fixture");
  return 0;
}
} // namespace durability_probe
