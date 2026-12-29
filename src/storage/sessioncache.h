#pragma once
#include <QByteArray>
#include <QHash>
#include <QSet>
#include <QString>
#include <QTemporaryFile>
#include <memory>
#include <atomic>
#include <mutex>

namespace SessionCache {
inline constexpr qsizetype leafBudget = 64 * 1024 * 1024;
inline constexpr qint64 inactiveBudget = 64LL * 1024 * 1024;
static_assert(leafBudget > 0 && inactiveBudget > 0);

// Count a shared string or persistent page only once per entry. Measuring
// a parked value must never read its backing file or warm the leaf cache.
class Usage final {
  QSet<const void *> seen;
public:
  qint64 bytes = 0;
  bool first(const void *p) {
    if (!p || seen.contains(p)) return false;
    seen.insert(p);
    return true;
  }
  void add(const QString &value) {
    if (!value.isEmpty() && first(value.constData()))
      bytes += value.size()*qint64(sizeof(QChar));
  }
};

// Private to one process. No on-disk identifiers, persistent index, or
// cross-session deserialization. A mapped extent pins its own file.
struct Slice {
  qint64 offset = 0;
  int bytes = -1;
};
class File final {
  friend class Writer;
  mutable QTemporaryFile file;
  mutable std::mutex position;
  uchar *mapping = nullptr;
  qint64 used = 0;
  bool ok = false;
  Slice append(const char *data, int bytes);
  bool seal();

public:
  File();
  ~File();
  File(const File &) = delete;
  QByteArray view(Slice slice) const;
  QString text(Slice slice) const;
};

class Writer final {
  std::shared_ptr<File> file = std::make_shared<File>();
  QHash<QString, Slice> strings;

public:
  // Only held while preparing a candidate, never retained by a history
  // endpoint. The original pages stay alive until seal succeeds.
  QHash<const void *, std::shared_ptr<const void>> pages;
  QHash<const void *, std::shared_ptr<void>> values;
  QList<QString> pins;
  Slice put(const QString &value);
  Slice put(const QByteArray &value) { return file->append(value.constData(), int(value.size())); }
  std::shared_ptr<const File> backing() const { return file; }
  [[nodiscard]] bool seal() { return file->seal(); }
};

// Copies share the same lazy value. Never hand a Qt caller a QString
// borrowing mapped bytes: the caller may outlive the entire notebook.
class Text final {
  struct Saved {
    std::once_flag once;
    std::shared_ptr<const File> file;
    Slice slice;
    QString loaded;
    std::atomic<bool> resident{false};
    const QString &get();
  };
  QString value;
  std::shared_ptr<Saved> saved;

public:
  Text() = default;
  Text(QString text) : value(std::move(text)) {}
  const QString &get() const { return saved ? saved->get() : value; }
  QString copy() const { return saved ? saved->file->text(saved->slice) : value; }
  void measure(Usage &usage) const {
    if (!saved) usage.add(value);
    else if (saved->resident) usage.add(saved->loaded);
  }
  void park(Writer &writer);
};
} // namespace SessionCache
