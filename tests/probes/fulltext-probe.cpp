#include "storage/appcache.h"
#include "storage/fulltext.h"
#include "storage/mdstore.h"

namespace fulltext_probe {
static void check(bool ok, const char *message) {
  if (!ok)
    qFatal("fulltext: %s", message);
}

int run(int argc, char **argv) {
  QTemporaryDir temp;
  check(temp.isValid(), "temporary directory");
  qputenv("XDG_CACHE_HOME", temp.filePath("cache").toUtf8());
  QCoreApplication app(argc, argv);
  app.setApplicationName("GuidanceFullTextProbe");
  const QDir dir(temp.filePath("book"));
  check(dir.mkpath("main"), "fixture directory");
  auto row = [](const QString &id) {
    return QJsonObject{{"sourcePath", id}, {"file", "main/" + id + ".md"}};
  };
  auto put = [&](const QJsonObject &item, const QString &body) {
    QSaveFile file(dir.filePath(item["file"].toString()));
    const auto bytes = body.toUtf8();
    check(file.open(QIODevice::WriteOnly) && file.write(bytes) == bytes.size() && file.commit(),
          "create or replace fixture");
  };
  auto a = row("alpha"), b = row("beta"), c = row("gamma"), d = row("delta");
  a["readOnly"] = true;
  c["private"] = true;
  const QString body = "🔎繁體髮型，作業系統\nAbCd 𠀀🙂 #abc";
  put(a, body);
  put(b, "hello, 123");
  put(c, "direct private");
  put(d, "inherited private");
  const QJsonArray rows{a, b, c, d};
  const QSet<QString> hidden{"delta"};
  const QString absent = "从未出现的唯一词串";
  check(FullText::Reader(dir, absent).mayContain(a), "no index passes through");
  const auto initial = FullText::lookup(dir, rows, hidden, "繁体发型");
  check(initial.ready && initial.indexed == 2 && initial.updated == 2 && !initial.skipped &&
            initial.mayContain("alpha") && !initial.mayContain("beta") &&
            initial.mayContain("gamma") && initial.mayContain("delta"), "initial index and privacy");
  const auto warm = FullText::lookup(dir, rows, hidden, absent);
  check(warm.ready && !warm.updated && !warm.removed && !warm.mayContain("alpha"), "warm index");
  FullText::Matcher matcher;
  for (const auto &q : QStringList{"繁体发型", "體發型", "aBcD", "𠀀🙂", "🔎", "型，", "作業系統"}) {
    matcher.set(q, true, false);
    check(matcher.contains(body) && FullText::Reader(dir, q).mayContain(a),
          "substring, variants, case folding and Unicode");
  }
  matcher.set("繁体发型", false, false);
  check(!matcher.contains(body), "exact simplified match");
  matcher.set("abcd", true, true);
  check(!matcher.contains(body), "case sensitive match");
  matcher.set("abcd 繁体", true, false, true);
  check(matcher.indexIn(body) == 2 && !matcher.contains("abcd only") &&
            FullText::Reader(dir, "abcd 繁体", true).mayContain(a), "unordered word conjunction");
  matcher.set("计算机网络", false, false, true);
  check(matcher.contains("网络与计算机"), "ICU Chinese word boundaries");
  matcher.set("+++", false, true, true);
  check(matcher.contains("C+++") && !matcher.contains("C"), "punctuation-only query");
  FullText::Reader stale(dir, "other, 456");
  check(!stale.mayContain(b), "cache hit for negative candidate");
  put(b, "other, 456");
  check(stale.mayContain(b), "same-size atomic replacement bypasses stale signature");
  const auto edited = FullText::lookup(dir, rows, hidden, "other, 456");
  check(edited.ready && edited.updated == 1 && edited.mayContain("beta"), "incremental update");
  const auto purged = FullText::lookup(dir, QJsonArray{a, b}, {"alpha"});
  check(purged.ready && purged.indexed == 1 && purged.removed == 1 &&
            FullText::Reader(dir, absent).mayContain(a), "public to inherited private");
  const QDir cache(QDir(QStandardPaths::writableLocation(QStandardPaths::CacheLocation))
                       .filePath("fulltext/" + AppCache::pathId(dir.canonicalPath())));
  check(!cache.exists("private"), "private indexing is opt-in");
  const auto opted = FullText::lookup(dir, rows, {"alpha", "delta"}, absent, false, false, true);
  check(opted.ready && opted.updated == 3 && opted.indexed == 4 && cache.exists("private") &&
            !opted.mayContain("gamma") && !opted.mayContain("delta"), "separate private index");
  FullText::Reader ordinary(dir, absent), privateSearch(dir, absent, false, true);
  check(ordinary.mayContain(c) && ordinary.mayContain(d) &&
            !privateSearch.mayContain(c) && !privateSearch.mayContain(d) &&
            FullText::Reader(dir, "inherited", false, true).mayContain(d),
        "private records only used when allowed");
  QLockFile cancel(cache.filePath("clear-private.lock"));
  check(cancel.tryLock() && !FullText::lookup(dir, rows, hidden, {}, false, false, true).ready,
        "no private writes during removal");
  cancel.unlock();
  QString error;
  check(FullText::clearPrivate(dir, error) && !cache.exists("private") &&
            FullText::clearPrivate(dir, error) && FullText::Reader(dir, absent, false, true).mayContain(c) &&
            !FullText::Reader(dir, absent).mayContain(b), "private removal leaves public records intact");
  const std::atomic_bool cancelled{true};
  check(!FullText::lookup(dir, rows, hidden, {}, false, false, true, &cancelled).ready &&
            !cache.exists("private"), "queued indexing cannot recreate a cleared private cache");
  const auto shards = cache.entryList({"*.idx"}, QDir::Files);
  check(shards.size() == 1, "only one public record");
  QFile shard(cache.filePath(shards.first()));
  check(shard.open(QIODevice::ReadWrite) && !shard.readAll().contains("other, 456") &&
            shard.resize(15), "cache excludes original text and can be damaged");
  shard.close();
  check(FullText::Reader(dir, absent).mayContain(b), "corrupt cache passes through");
  check(FullText::lookup(dir, {b}, {}).updated == 1, "corrupt shard is rebuilt");
  check(FullText::lookup(dir, {b}, {}, {}, false, true).updated == 1, "forced rebuild");
  put(a, "汉**字**测试");
  put(d, "&#27721;字");
  const auto changed = FullText::lookup(dir, {a, d}, {});
  check(changed.ready && changed.updated == 2 && changed.removed == 1 &&
            FullText::Reader(dir, absent).mayContain(b), "catalog add and delete");
  FullText::Reader rendered(dir, "汉字");
  check(rendered.mayContain(a, true) && rendered.mayContain(d, true),
        "rendered text split across formatting or entities");
  put(QJsonObject{{"file", MdStore::richFile(a["file"].toString())}}, "rich text");
  check(FullText::Reader(dir, absent).mayContain(a, true), "HTML sidecar bypass");
  check(QFile::remove(dir.filePath(a["file"].toString())), "remove file");
  const auto missing = FullText::lookup(dir, {a, d}, {}, absent);
  check(missing.ready && missing.skipped == 1 && missing.mayContain("alpha"),
        "missing files must fall through to normal error handling");
  QLockFile current(cache.filePath("index.lock"));
  check(current.tryLock(), "lock current cache");
  const QDir sibling(QFileInfo(cache.absolutePath()).absoluteDir().filePath(AppCache::pathId("inactive")));
  check(sibling.mkpath("private") && MdStore::writeBytes(sibling.filePath("aa.idx"), "old") &&
        MdStore::writeBytes(sibling.filePath("private/bb.idx"), "secret") &&
        MdStore::writeBytes(sibling.filePath("notes.idx"), "keep"), "second notebook cache");
  QLockFile busy(sibling.filePath("index.lock"));
  check(busy.tryLock(), "simulate an active writer");
  FullText::trimCache(cache, 1, 100);
  check(sibling.exists("aa.idx") && sibling.exists("private/bb.idx") &&
        FullText::Reader(dir, absent).mayContain(d), "skip locked writer, evicted shards fall through");
  busy.unlock();
  current.unlock();
  check(FullText::lookup(dir, {d}, {}).updated == 1 && current.tryLock(), "rebuild evicted shard");
  FullText::trimCache(cache, 1 << 20, 2);
  check(!sibling.exists("aa.idx") && !sibling.exists("private/bb.idx") &&
        sibling.exists("notes.idx") && !FullText::Reader(dir, absent).mayContain(d),
        "trim old public and private shards first, preserve unrelated files");
  return 0;
}
} // namespace fulltext_probe
