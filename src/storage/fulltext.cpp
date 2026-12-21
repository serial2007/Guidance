#include "storage/fulltext.h"
#include "storage/appcache.h"
#include "storage/mdstore.h"
#include <unicode/brkiter.h>
#include <unicode/locid.h>
#ifdef Q_OS_WIN
#include <qt_windows.h>
#else
#include <sys/stat.h>
#endif

namespace FullText {
namespace {
QStringList terms(const QString &needle, bool words) {
  QStringList result;
  if (words && !needle.isEmpty()) {
    UErrorCode status = U_ZERO_ERROR;
    icu::UnicodeString text(false, needle.utf16(), int(needle.size()));
    std::unique_ptr<icu::BreakIterator> split(
        icu::BreakIterator::createWordInstance(icu::Locale::getChinese(), status));
    if (U_SUCCESS(status) && split) {
      split->setText(text);
      int start = split->first();
      for (int end = split->next(); end != icu::BreakIterator::DONE;
           start = end, end = split->next())
        if (split->getRuleStatus() >= UBRK_WORD_NONE_LIMIT)
          result.append(needle.mid(start, end - start));
      result.removeDuplicates();
    }
  }
  if (result.isEmpty())
    result.append(needle);
  return result;
}

// A per-document Bloom signature over Unicode uni/bi/trigrams. There is no
// vocabulary file and no copy of the text. A hit still needs literal matching.
// Keep bucket sizes bounded even for very long or repetitive notes.
constexpr int MaxFilter = 128 * 1024;
constexpr int MaxShard = 128 * 1024 * 1024;
constexpr int Shards = 256;
constexpr int DigestSize = 32;
constexpr int StampSize = 5 * sizeof(quint64);

quint64 mix(quint64 key) {
  key = (key ^ (key >> 30)) * 0xbf58476d1ce4e5b9ULL;
  key = (key ^ (key >> 27)) * 0x94d049bb133111ebULL;
  return key ^ (key >> 31);
}

template <class F> void grams(QStringView text, F emitGram) {
  quint64 prev = 0, pair = 0;
  for (qsizetype i = 0; i < text.size();) {
    char32_t ch = text.at(i++).unicode();
    if (QChar::isHighSurrogate(ch) && i < text.size() && text.at(i).isLowSurrogate())
      ch = QChar::surrogateToUcs4(ch, text.at(i++).unicode());
    const bool han = QChar::script(ch) == QChar::Script_Han;
    // Reserve zero for missing history, so gram lengths remain distinct.
    const quint64 unit = 1 + (han ? SearchPattern::foldHan(ch) : QChar::toCaseFolded(ch));
    emitGram(mix(unit), han);
    if (prev)
      emitGram(mix((prev << 21) | unit), false);
    if (pair)
      emitGram(mix((pair << 21) | unit), false);
    pair = prev ? (prev << 21) | unit : 0;
    prev = unit;
  }
}

struct Query {
  QList<quint64> raw, han;
  Query(const QString &needle, bool words) {
    for (const auto &term : terms(needle, words))
      grams(term, [&](quint64 hash, bool singleHan) {
        if (raw.size() < 128)
          raw.append(hash);
        if (singleHan && han.size() < 32)
          han.append(hash);
      });
  }
};

struct Record {
  QByteArray stamp, bits;
  bool entities = false;

  void index(const QString &body) {
    int bytes = 64;
    while (bytes < MaxFilter && bytes < 2 * body.size())
      bytes *= 2;
    bits.fill(0, bytes);
    auto *out = reinterpret_cast<uchar *>(bits.data());
    const quint32 mask = bytes * 8 - 1;
    grams(body, [&](quint64 hash, bool) {
      for (int i = 0; i < 3; ++i, hash >>= 21) {
        const auto bit = hash & mask;
        out[bit >> 3] |= 1u << (bit & 7);
      }
    });
    // Repetitive long documents can have very few distinct grams. Halving
    // the mask folds the high half onto the low one without losing any hit.
    const int initial = bytes;
    while (bytes > 64) {
      int occupied = 0;
      for (int i = 0; i < bytes; i += 8)
        occupied += qPopulationCount(qFromUnaligned<quint64>(out + i));
      if (occupied > bytes * 5 / 4)
        break;
      bytes /= 2;
      for (int i = 0; i < bytes; ++i)
        out[i] |= out[i + bytes];
    }
    if (initial != bytes) {
      bits.resize(bytes);
      bits.squeeze();
    }
    entities = body.contains("&#");
  }

  bool maybe(const QList<quint64> &required) const {
    const quint32 mask = bits.size() * 8 - 1;
    const auto *in = reinterpret_cast<const uchar *>(bits.constData());
    for (auto hash : required)
      for (int i = 0; i < 3; ++i, hash >>= 21) {
        const auto bit = hash & mask;
        if (!(in[bit >> 3] & (1u << (bit & 7))))
          return false;
      }
    return true;
  }
};

// Include file identity and metadata change time to catch same-length edits,
// atomic replacements and external editors restoring the old mtime.
QByteArray fileStamp(const QString &path) {
  QByteArray result;
  QDataStream stream(&result, QIODevice::WriteOnly);
#ifdef Q_OS_WIN
  const auto native = QDir::toNativeSeparators(path);
  HANDLE handle = CreateFileW(reinterpret_cast<LPCWSTR>(native.utf16()), FILE_READ_ATTRIBUTES,
                              FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, nullptr,
                              OPEN_EXISTING, FILE_FLAG_OPEN_REPARSE_POINT, nullptr);
  if (handle == INVALID_HANDLE_VALUE)
    return {};
  BY_HANDLE_FILE_INFORMATION info;
  FILE_BASIC_INFO times;
  const bool ok = GetFileInformationByHandle(handle, &info) &&
                  GetFileInformationByHandleEx(handle, FileBasicInfo, &times, sizeof(times));
  CloseHandle(handle);
  if (!ok || (info.dwFileAttributes & (FILE_ATTRIBUTE_DIRECTORY | FILE_ATTRIBUTE_REPARSE_POINT)))
    return {};
  stream << quint64(info.dwVolumeSerialNumber)
         << ((quint64(info.nFileIndexHigh) << 32) | info.nFileIndexLow)
         << ((quint64(info.nFileSizeHigh) << 32) | info.nFileSizeLow)
         << quint64(times.LastWriteTime.QuadPart) << quint64(times.ChangeTime.QuadPart);
#else
  struct stat info;
  if (::lstat(QFile::encodeName(path).constData(), &info) != 0 || !S_ISREG(info.st_mode))
    return {};
  auto nanos = [](timespec time) { return quint64(time.tv_sec) * 1000000000 + time.tv_nsec; };
  stream << quint64(info.st_dev) << quint64(info.st_ino) << quint64(info.st_size);
#ifdef Q_OS_DARWIN
  stream << nanos(info.st_mtimespec) << nanos(info.st_ctimespec);
#else
  stream << nanos(info.st_mtim) << nanos(info.st_ctim);
#endif
#endif
  return result;
}

QString cacheRoot(const QDir &dir, bool create) {
  const auto book = dir.canonicalPath();
  const auto root = QStandardPaths::writableLocation(QStandardPaths::CacheLocation);
  if (book.isEmpty() || root.isEmpty())
    return {};
  const QFileInfo parent(QDir(root), "fulltext");
  if (parent.isSymLink() || parent.isJunction())
    return {};
  const auto name = QStringLiteral("fulltext/") + AppCache::pathId(book);
  if (create)
    return AppCache::directory(name);
  const QFileInfo info(QDir(root), name);
  return info.isDir() && !info.isSymLink() && !info.isJunction() ? info.filePath() : QString();
}

QByteArray digest(QByteArrayView input) {
  return QCryptographicHash::hash(input, QCryptographicHash::Sha256);
}

QByteArray keyFor(const QJsonObject &row) {
  return digest(row["sourcePath"].toString().toUtf8() + '\0' + row["file"].toString().toUtf8());
}

QString shardPath(const QString &root, int bucket) {
  return QDir(root).filePath(QStringLiteral("%1.idx").arg(bucket % Shards, 2, 16, QChar('0')));
}

using Shard = QHash<QByteArray, Record>;
const QByteArray Format = QByteArrayLiteral("GFT1-") + U_ICU_VERSION + "-" + QT_VERSION_STR + "\n";

// Never deserialize an untrusted array length directly through QDataStream.
// Reject a damaged shard as a whole, including any successfully read prefix.
Shard load(const QString &path) {
  QFile input(path);
  if (QFileInfo(path).isSymLink() || !input.open(QIODevice::ReadOnly) || input.size() > MaxShard)
    return {};
  QByteArray bytes = input.read(input.size());
  if (!input.atEnd() || !bytes.startsWith(Format) || bytes.size() > MaxShard ||
      bytes.size() < Format.size() + DigestSize ||
      digest(QByteArrayView(bytes).chopped(DigestSize)) != bytes.right(DigestSize))
    return {};
  bytes.chop(DigestSize);
  QDataStream stream(bytes);
  stream.skipRawData(Format.size());
  Shard records;
  while (!stream.atEnd()) {
    QByteArray key(DigestSize, Qt::Uninitialized);
    Record record;
    record.stamp.resize(StampSize);
    stream.readRawData(key.data(), DigestSize);
    stream.readRawData(record.stamp.data(), StampSize);
    quint32 size = 0;
    stream >> record.entities >> size;
    if (stream.status() != QDataStream::Ok || size < 64 || size > MaxFilter ||
        (size & (size - 1)) || records.contains(key))
      return {};
    record.bits.resize(size);
    if (stream.readRawData(record.bits.data(), size) != int(size))
      return {};
    records.insert(key, record);
  }
  return records;
}

// Repeated Find Next calls share immutable public shards. Re-check each shard
// once per reader, and the source file before using any negative result.
Shard readPublic(const QString &path) {
  struct Cached {
    QByteArray stamp;
    Shard records;
  };
  static QMutex mutex;
  static QCache<QString, Cached> cache(64 * 1024 * 1024);
  const auto stamp = fileStamp(path);
  if (stamp.isEmpty())
    return {};
  {
    QMutexLocker guard(&mutex);
    const auto *entry = cache.object(path);
    if (entry && entry->stamp == stamp)
      return entry->records;
  }
  const auto records = load(path);
  if (!records.isEmpty()) {
    const auto cost = QFileInfo(path).size() + records.size() * 128;
    QMutexLocker guard(&mutex);
    AppCache::retain(cache, path, new Cached{stamp, records}, cost);
  }
  return records;
}

bool save(const QString &path, const Shard &records) {
  if (QFileInfo(path).isSymLink())
    return false;
  if (records.isEmpty())
    return !QFileInfo::exists(path) || QFile::remove(path);
  QByteArray bytes = Format;
  QDataStream stream(&bytes, QIODevice::Append);
  for (auto it = records.cbegin(); it != records.cend(); ++it) {
    stream.writeRawData(it.key().constData(), DigestSize);
    stream.writeRawData(it->stamp.constData(), StampSize);
    stream << it->entities << quint32(it->bits.size());
    stream.writeRawData(it->bits.constData(), it->bits.size());
    if (stream.status() != QDataStream::Ok || bytes.size() > MaxShard - DigestSize)
      return false;
  }
  bytes += digest(bytes);
  QSaveFile output(path);
  return output.open(QIODevice::WriteOnly) && output.write(bytes) == bytes.size() && output.commit();
}
} // namespace

void trimCache(const QDir &active, qint64 maxBytes, int maxFiles, bool privateLocked) {
  struct Book {
    QString path;
    QList<QFileInfo> files;
    QDateTime newest;
  };
  static const QRegularExpression bookId("^[0-9a-f]{64}$"), shard("^[0-9a-f]{2}[.]idx$");
  const auto parent = QFileInfo(active.absolutePath()).absoluteDir();
  // Only one cross-book sweeper. The individual locks below are always
  // non-blocking, so two writers can never wait on each other's notebook.
  QLockFile cleanup(parent.filePath(".trim.lock"));
  cleanup.setStaleLockTime(0);
  if (!cleanup.tryLock(1000))
    return;
  QList<Book> books;
  AppCache::Usage usage;
  for (const auto &dir : parent.entryInfoList(QDir::Dirs | QDir::NoDotAndDotDot | QDir::NoSymLinks,
                                               QDir::Unsorted)) {
    if (dir.isJunction() || !bookId.match(dir.fileName()).hasMatch())
      continue;
    Book book{dir.absoluteFilePath(), {}, {}};
    const auto collect = [&](const QDir &source) {
      const auto entries = source.entryInfoList({"*.idx"}, QDir::Files | QDir::NoSymLinks, QDir::Unsorted);
      for (const auto &file : entries) {
        if (!shard.match(file.fileName()).hasMatch())
          continue;
        book.files.append(file);
        book.newest = qMax(book.newest, file.lastModified());
        usage.bytes += file.size();
        ++usage.files;
      }
    };
    collect(QDir(book.path));
    const QFileInfo priv(QDir(book.path), "private");
    if (priv.isDir() && !priv.isSymLink() && !priv.isJunction())
      collect(QDir(priv.filePath()));
    if (!book.files.isEmpty())
      books.append(std::move(book));
  }
  if (usage.bytes <= maxBytes && usage.files <= maxFiles)
    return;
  const auto targetBytes = usage.bytes > maxBytes ? maxBytes * 3 / 4 : maxBytes;
  const auto targetFiles = usage.files > maxFiles ? maxFiles * 3 / 4 : maxFiles;
  // Prefer the notebook being updated. If it alone exceeds the budget,
  // its oldest shards can also go. A missing shard always falls back to text.
  const auto current = active.absolutePath();
  std::sort(books.begin(), books.end(), [&](const Book &a, const Book &b) {
    if ((a.path == current) != (b.path == current))
      return b.path == current;
    return a.newest < b.newest;
  });
  for (auto &book : books) {
    if (usage.bytes <= targetBytes && usage.files <= targetFiles)
      break;
    QLockFile lock(QDir(book.path).filePath("index.lock"));
    lock.setStaleLockTime(0);
    if (book.path != current && !lock.tryLock())
      continue;
    QLockFile secret(QDir(book.path).filePath("private.lock"));
    secret.setStaleLockTime(0);
    if (!(privateLocked && book.path == current) && !secret.tryLock())
      continue;
    std::sort(book.files.begin(), book.files.end(), [](const auto &a, const auto &b) {
      return a.lastModified() < b.lastModified();
    });
    for (const auto &file : std::as_const(book.files)) {
      if (usage.bytes <= targetBytes && usage.files <= targetFiles)
        break;
      const QFileInfo now(file.filePath()), folder(file.absolutePath());
      if (folder.isSymLink() || folder.isJunction() || now.isSymLink() ||
          now.size() != file.size() || now.lastModified() != file.lastModified())
        continue;
      if (QFile::remove(file.filePath())) {
        usage.bytes -= file.size();
        --usage.files;
      }
    }
  }
}

void Matcher::set(const QString &needle, bool variants, bool caseSensitive, bool words) {
  patterns.clear();
  for (const auto &term : terms(needle, words)) {
    SearchPattern pattern;
    pattern.set(term, variants, caseSensitive);
    patterns.append(pattern);
  }
}

qsizetype Matcher::indexIn(const QString &text, int *length) const {
  qsizetype first = -1;
  for (const auto &pattern : patterns) {
    const auto pos = pattern.indexIn(text);
    if (pos < 0)
      return -1;
    if (first < 0 || pos < first) {
      first = pos;
      if (length)
        *length = pattern.needle().size();
    }
  }
  return first;
}

Result lookup(const QDir &dir, const QJsonArray &rows, const QSet<QString> &hidden,
              const QString &needle, bool words, bool rebuild, bool includePrivate,
              const std::atomic_bool *cancelled) {
  Result result;
  const auto root = cacheRoot(dir, true);
  if (root.isEmpty()) {
    result.error = "无法创建全文索引缓存目录。";
    return result;
  }
  QLockFile lock(QDir(root).filePath("index.lock"));
  lock.setStaleLockTime(0);
  if (!lock.tryLock()) {
    result.error = "全文索引正在更新或无法锁定。";
    return result;
  }
  qint64 written = 0;
  const auto trim = qScopeGuard([&] {
    if (written)
      trimCache(QDir(root));
  });
  const auto privateRoot = QDir(root).filePath("private");
  const auto cancel = QDir(root).filePath("clear-private.lock");
  const auto stopped = [&] {
    return (cancelled && cancelled->load()) || (includePrivate && QFileInfo::exists(cancel));
  };
  QLockFile writer(QDir(root).filePath("private.lock"));
  writer.setStaleLockTime(0);
  if (includePrivate) {
    QLockFile gate(cancel);
    gate.setStaleLockTime(0);
    if (!writer.tryLock() || !gate.tryLock() || (cancelled && cancelled->load())) {
      result.error = "私密索引正在清理。";
      return result;
    }
    const QFileInfo info(privateRoot);
    if (info.isSymLink() || info.isJunction() ||
        (!info.isDir() && !QDir().mkdir(privateRoot, QFileDevice::ReadOwner |
                                                        QFileDevice::WriteOwner | QFileDevice::ExeOwner))) {
      result.error = "无法创建私密索引缓存目录。";
      return result;
    }
  }
  const Query query(needle, words);
  QList<QPair<qsizetype, QByteArray>> groups[2 * Shards];
  for (qsizetype i = 0; i < rows.size(); ++i) {
    if (i % 64 == 0 && cancelled && cancelled->load()) {
      result.error = "全文索引更新已取消。";
      return result;
    }
    const auto row = rows.at(i).toObject();
    const bool secret = row["private"].toBool() || hidden.contains(row["sourcePath"].toString());
    if (secret && !includePrivate)
      continue;
    const auto key = keyFor(row);
    groups[uchar(key.front()) + (secret ? Shards : 0)].append({i, key});
  }
  for (int bucket = 0; bucket < (includePrivate ? 2 : 1) * Shards; ++bucket) {
    if (stopped()) {
      result.error = "全文索引更新已取消。";
      return result;
    }
    const auto path = shardPath(bucket < Shards ? root : privateRoot, bucket);
    const bool exists = QFileInfo::exists(path);
    if (groups[bucket].isEmpty() && !exists)
      continue;
    auto old = exists && !rebuild ? load(path) : Shard();
    bool changed = (exists && old.isEmpty());
    Shard next;
    int processed = 0;
    for (const auto &member : std::as_const(groups[bucket])) {
      if (++processed % 16 == 0 && stopped()) {
        result.error = "全文索引更新已取消。";
        return result;
      }
      const auto row = rows.at(member.first).toObject();
      const auto &key = member.second;
      const auto file = dir.absoluteFilePath(row["file"].toString());
      const auto stamp = fileStamp(file);
      if (stamp.isEmpty()) {
        ++result.skipped;
        continue;
      }
      Record record = old.take(key);
      if (record.stamp != stamp) {
        changed = true;
        QString body, rich;
        QByteArray revision;
        bool bom;
        if (!MdStore::readContent(dir, row, body, rich, bom, revision) || fileStamp(file) != stamp) {
          ++result.skipped;
          continue;
        }
        record.stamp = stamp;
        record.index(body);
        ++result.updated;
      }
      if (!record.maybe(query.raw))
        result.misses.insert(row["sourcePath"].toString());
      next.insert(key, record);
      ++result.indexed;
    }
    result.removed += old.size();
    if (changed || !old.isEmpty()) {
      if (!save(path, next)) {
        result.error = "无法写入全文索引缓存。";
        return result;
      }
      written += QFileInfo(path).size();
      // Do not wait for a very large first build to finish before evicting.
      if (written >= (32LL << 20)) {
        trimCache(QDir(root), CacheBytes, CacheFiles, includePrivate);
        written = 0;
      }
    }
  }
  result.ready = true;
  return result;
}

bool clearPrivate(const QDir &dir, QString &error) {
  const auto root = cacheRoot(dir, false);
  if (root.isEmpty())
    return true;
  // Signal active writers before waiting. Keep new writers out until all
  // private files have been removed. Public-only indexing can run alongside.
  QLockFile cancel(QDir(root).filePath("clear-private.lock"));
  QLockFile writer(QDir(root).filePath("private.lock"));
  cancel.setStaleLockTime(0);
  writer.setStaleLockTime(0);
  if (!cancel.tryLock(1000) || !writer.tryLock(30000)) {
    error = "无法停止私密索引更新。";
    return false;
  }
  const auto path = QDir(root).filePath("private");
  const QFileInfo info(path);
  if (info.isSymLink() || info.isJunction()) {
    error = "私密索引目录异常。";
    return false;
  }
  if (!info.exists())
    return true;
  for (int bucket = 0; bucket < Shards; ++bucket) {
    const auto file = shardPath(path, bucket);
    if (QFileInfo::exists(file) && !QFile::remove(file)) {
      error = "无法删除私密索引。";
      return false;
    }
  }
  if (!QDir().rmdir(path)) {
    error = "无法移除私密索引目录。";
    return false;
  }
  return true;
}

struct Reader::Data {
  struct Match {
    QByteArray stamp;
    bool raw, rendered;
  };
  QDir dir;
  QString root, privateRoot;
  Query query;
  QHash<int, QHash<QByteArray, Match>> shards;

  Data(const QDir &book, const QString &needle, bool words)
      : dir(book), root(cacheRoot(book, false)), query(root.isEmpty() ? QString() : needle, words) {}

  const Match *find(const QByteArray &key, bool secret) {
    const int bucket = uchar(key.front()) + (secret ? Shards : 0);
    auto shard = shards.find(bucket);
    if (shard == shards.end()) {
      const auto path = shardPath(secret ? privateRoot : root, bucket);
      const auto records = secret ? load(path) : readPublic(path);
      // Drop signatures as soon as a shard has been evaluated. A long
      // interactive scan should retain only stamps and query results.
      shard = shards.insert(bucket, {});
      shard->reserve(records.size());
      for (auto it = records.cbegin(); it != records.cend(); ++it)
        shard->insert(it.key(), {it->stamp, it->maybe(query.raw), it->entities || it->maybe(query.han)});
    }
    const auto record = shard->constFind(key);
    return record == shard->cend() ? nullptr : &record.value();
  }
};

Reader::Reader(const QDir &dir, const QString &needle, bool words, bool includePrivate)
    : data(std::make_unique<Data>(dir, needle, words)) {
  if (includePrivate && !data->root.isEmpty()) {
    const QFileInfo info(QDir(data->root), "private");
    if (info.isDir() && !info.isSymLink() && !info.isJunction())
      data->privateRoot = info.filePath();
  }
}
Reader::~Reader() = default;

bool Reader::mayContain(const QJsonObject &row, bool rendered) {
  const auto &required = rendered ? data->query.han : data->query.raw;
  if (data->root.isEmpty() || required.isEmpty())
    return true;
  const auto key = keyFor(row);
  auto *record = row["private"].toBool() ? nullptr : data->find(key, false);
  if (!record && !data->privateRoot.isEmpty())
    record = data->find(key, true);
  if (!record || (rendered ? record->rendered : record->raw))
    return true;
  const auto path = data->dir.absoluteFilePath(row["file"].toString());
  // Formatting can split a word or supply characters through an HTML sidecar.
  return (rendered && QFileInfo::exists(MdStore::richFile(path))) || fileStamp(path) != record->stamp;
}
} // namespace FullText
