#pragma once
#include "editor/searchpattern.h"
#include <QDir>
#include <QJsonArray>
#include <QJsonObject>
#include <QSet>
#include <atomic>
#include <memory>

namespace FullText {
// In word mode all ICU terms must occur in the same field, in any order.
// Matching always uses the original text, preserving its UTF-16 offsets.
class Matcher {
  QList<SearchPattern> patterns;

public:
  void set(const QString &needle, bool variants, bool caseSensitive, bool words = false);
  qsizetype indexIn(const QString &text, int *length = nullptr) const;
  bool contains(const QString &text) const { return indexIn(text) >= 0; }
};

struct Result {
  bool ready = false;
  QString error;
  int indexed = 0, updated = 0, removed = 0, skipped = 0;
  QSet<QString> misses;
  bool mayContain(const QString &id) const { return !ready || !misses.contains(id); }
};

// Supply the complete catalog and inherited privacy set, even for scoped
// searches. Only body candidates are filtered. Check visibility and titles
// separately, and verify positive candidates with Matcher.
Result lookup(const QDir &dir, const QJsonArray &rows, const QSet<QString> &hidden,
              const QString &needle = {}, bool words = false, bool rebuild = false,
              bool includePrivate = false, const std::atomic_bool *cancelled = nullptr);
bool clearPrivate(const QDir &dir, QString &error);

// Called only by a writer while it holds the active notebook's index.lock.
inline constexpr qint64 CacheBytes = 256LL << 20;
inline constexpr int CacheFiles = 8192;
void trimCache(const QDir &active, qint64 maxBytes = CacheBytes, int maxFiles = CacheFiles,
               bool privateLocked = false);

// Read only existing shards, lazily. Missing/stale records pass through. The
// caller must bypass this check for unsaved edits and enforce its privacy scope.
class Reader {
  struct Data;
  std::unique_ptr<Data> data;

public:
  Reader(const QDir &dir, const QString &needle, bool words = false, bool includePrivate = false);
  ~Reader();
  bool mayContain(const QJsonObject &row, bool rendered = false);
};
} // namespace FullText
