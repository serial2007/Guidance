#include "tests/probe.h"

namespace distributed_metadata_probe {
static void check(bool ok, const char *reason) {
  if (!ok)
    qFatal("distributed storage: %s", reason);
}
int run(int argc, char **argv) {
  QApplication app(argc, argv);
  QTemporaryDir data;
  dataDirectory() = data.path();
  const QDir dir(data.path());
  const auto marker = dir.filePath("notebook.json");
  const QString root = "main/课程/", meta = root + "assets/guidance/";
  const auto home = root + "README.md";
  check(dir.mkpath(root), "create directory");
  const QByteArray body = QByteArray("\xef\xbb\xbf") + "a **词** \r\n\r\n<ruby>京<rt>きょう</rt></ruby>\r\n";
  auto write = [&](const QString &name, const QByteArray &bytes) {
    check(MdStore::writeBytes(dir.filePath(name), bytes), "write fixture");
  };
  auto read = [&](const QString &name) {
    QByteArray bytes;
    check(MdStore::readBytes(dir.filePath(name), bytes), "read fixture");
    return bytes;
  };
  write(home, body);
  for (const QString name : {"A", "B", "C", "D"})
    write(root + name + ".md", body + name.toUtf8());
  QByteArray rev;
  QJsonArray rows;
  check(MdStore::discover(dir, rows) && rows.size() == 5, "discover from paths");
  auto save = [&](const QSet<QString> &moved = {}) {
    QString error;
    MdStore::SaveBatch batch;
    QByteArray next;
    if (!batch.stageIndex(dir, rows, rev, error, &next, moved) || !batch.commit(error))
      qFatal("stage: %s", qPrintable(error));
    QJsonArray disk;
    check(MdStore::readIndex(marker, disk, &rev) && rev == next && disk == rows, "round trip order or revision");
  };
  save();
  const auto fixed = read(marker);
  check(!fixed.contains("atlases") && !dir.exists(root + "atlas.json") && !dir.exists(root + "assets"),
        "defaults created a list or metadata directory");
  auto snapshot = [&] {
    QMap<QString, QByteArray> state;
    for (const auto &name : MdStore::metadataFiles(dir, rows)) {
      check(name.startsWith(meta), "metadata outside assets");
      const auto bytes = read(name);
      const auto record = QJsonDocument::fromJson(bytes).object();
      for (const auto *key : {"items", "id", "sourcePath", "owner", "file"})
        check(!record.contains(key), "redundant data persisted");
      state[name.mid(meta.size())] = bytes;
    }
    check(read(marker) == fixed && read(home) == body, "marker or home changed");
    for (const QString name : {"A", "B", "C", "D"})
      check(read(root + name + ".md") == body + name.toUtf8(), "body was rewritten");
    return state;
  };
  auto state = snapshot();
  auto changedOnly = [&](QString name) {
    auto current = snapshot();
    if (!name.isEmpty()) {
      check(current.value(name) != state.value(name), "expected change missing");
      current.remove(name);
      state.remove(name);
    }
    check(current == state, "unrelated metadata changed");
    state = snapshot();
  };
  save();
  changedOnly({});
  rows.insert(2, rows.takeAt(4));
  save({root + "D.md"});
  changedOnly("D.md.json");
  check(state["D.md.json"].contains("\"order\""), "manual placement missing");
  auto b = rows[3].toObject();
  b["private"] = true;
  rows[3] = b;
  save();
  changedOnly("B.md.json");
  check(!state["B.md.json"].contains("\"order\""), "changing privacy created a rank");
  rows.insert(4, rows.takeAt(2));
  save({root + "D.md"});
  changedOnly("D.md.json");
  check(!dir.exists(meta + "D.md.json"), "natural order must remove last override");
  b.remove("private");
  rows[2] = b;
  save();
  changedOnly("B.md.json");
  check(state.isEmpty(), "reset should remove the last metadata file");
  const auto record = QJsonDocument(QJsonObject{{"version", MdStore::Version}, {"readOnly", true}}).toJson();
  for (const QString name : {"C.md.json", "A.md.json"}) {
    write(meta + name, record);
    changedOnly(name);
    QJsonArray loaded;
    check(MdStore::readIndex(marker, loaded) && loaded[3].toObject()["readOnly"].toBool(), "partial sync lost flag");
  }
  MdStore::SaveBatch stale;
  QString error;
  check(!stale.stageIndex(dir, rows, rev, error), "stale revision allowed overwrite");
  changedOnly({});
  QJsonArray loaded;
  write(root + "atlas.json", "{}");
  check(!MdStore::readIndex(marker, loaded) && QFile::remove(dir.filePath(root + "atlas.json")), "mixed schema accepted");
  write(meta + "D.md.json", "{");
  check(!MdStore::readIndex(marker, loaded), "truncated metadata accepted");
  check(QFile::remove(dir.filePath(meta + "D.md.json")), "remove partial file");
  check(QFile::rename(dir.filePath(root + "C.md"), dir.filePath(root + "renamed.md")), "external rename");
  check(MdStore::readIndex(marker, loaded, &rev), "read after external rename");
  // Retain the missing record without writing it, locking it, or applying
  // its read-only flag to the renamed document. The next revision must
  // include it so a second save does not report a spurious conflict.
  rows = loaded;
  const auto lock = MdStore::tryWriteLock(dir.filePath(meta + "C.md.json"));
  check(bool(lock), "lock pending record");
  save();
  auto existing = rows[2].toObject();
  existing["private"] = true;
  rows[2] = existing;
  save();
  check(read(meta + "C.md.json") == record && !dir.exists(root + "C.md") &&
        !dir.exists(meta + "renamed.md.json") && read(root + "renamed.md") == body + "C",
        "unrelated save lost or reassigned pending metadata");
  auto claimed = rows;
  auto page = claimed.last().toObject();
  page["file"] = root + "c.md";
  claimed[claimed.size() - 1] = page;
  MdStore::SaveBatch conflict;
  check(!conflict.stageIndex(dir, claimed, rev, error), "reused pending path with different case");
  write(root + "C.md", body + "returned");
  MdStore::SaveBatch late;
  check(!late.stageIndex(dir, rows, rev, error), "late body did not invalidate stale snapshot");
  check(MdStore::readIndex(marker, rows, &rev) && rows.size() == 6 &&
        rows[3].toObject()["readOnly"].toBool() && !rows.last().toObject()["readOnly"].toBool(),
        "returned page did not recover its own protection");
  save();
  check(read(meta + "C.md.json") == record, "returned metadata changed");
  return 0;
}
} // namespace distributed_metadata_probe
