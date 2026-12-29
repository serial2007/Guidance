#include "storage/sessioncache.h"
#include "storage/appcache.h"
#include <atomic>
#include <cstring>

namespace SessionCache {
namespace {
// A full cache retains the next candidate in memory. Never evict a live
// draft, undo command or conflict in order to make room for another one.
std::atomic<qint64> allocated{0};
constexpr qint64 limit = 512LL << 20;
} // namespace
File::File() {
  const auto root = AppCache::directory("inactive");
  if (root.isEmpty()) return;
  file.setFileTemplate(QDir(root).filePath("view-XXXXXX"));
  file.setAutoRemove(true);
  ok = file.open();
}
File::~File() {
  if (mapping) file.unmap(mapping);
  file.close();
  allocated.fetch_sub(used);
}
Slice File::append(const char *data, int bytes) {
  if (!ok || mapping || bytes < 0) {
    ok = false;
    return {};
  }
  const qint64 pos = used;
  if (allocated.fetch_add(bytes) + bytes > limit) {
    allocated.fetch_sub(bytes);
    ok = false;
    return {};
  }
  used += bytes;
  if (file.write(data, bytes) != bytes) ok = false;
  return {pos, bytes};
}
bool File::seal() {
  if (!ok) return false;
  if (!used) return true;
  if (!file.flush() || file.size() != used) return false;
  mapping = file.map(0, used);
  return mapping != nullptr;
}
QByteArray File::view(Slice slice) const {
  if (!slice.bytes) return QByteArray("");
  return QByteArray::fromRawData(reinterpret_cast<const char *>(mapping + slice.offset), slice.bytes);
}
QString File::text(Slice slice) const {
  if (slice.bytes < 0) return {};
  if (slice.bytes == 0) return QStringLiteral("");
  QString value(slice.bytes / 2, Qt::Uninitialized);
  // File reads go straight into the destination QString. Touching the
  // mapping for every large string would also keep all those mapped pages
  // resident after a walk through the notebook. The already secured mapping
  // remains usable for small records and on a short read.
  if (slice.bytes >= 4096) {
    std::lock_guard<std::mutex> lock(position);
    if (file.seek(slice.offset) &&
        file.read(reinterpret_cast<char *>(value.data()), slice.bytes) == slice.bytes)
      return value;
  }
  std::memcpy(value.data(), mapping + slice.offset, slice.bytes);
  return value;
}
Slice Writer::put(const QString &value) {
  if (value.isNull()) return {};
  const auto existing = strings.constFind(value);
  if (existing != strings.cend()) return *existing;
  if (value.size() > limit / 2) return file->append(nullptr, -1);
  const auto span = file->append(reinterpret_cast<const char *>(value.constData()), int(value.size() * 2));
  strings.insert(value, span);
  return span;
}
const QString &Text::Saved::get() {
  std::call_once(once, [this] { loaded = file->text(slice); resident = true; });
  return loaded;
}
void Text::park(Writer &writer) {
  const void *identity = saved ? static_cast<const void *>(saved.get()) : value.constData();
  const auto known = writer.values.constFind(identity);
  if (known != writer.values.cend()) {
    saved = std::static_pointer_cast<Saved>(*known);
    value.clear();
    return;
  }
  if (saved) {
    // Do not write a previously paged snapshot a second time.
    auto cold = std::make_shared<Saved>();
    cold->file = saved->file;
    cold->slice = saved->slice;
    saved = std::move(cold);
    writer.values.insert(identity, saved);
    return;
  }
  if (value.isEmpty()) return;
  saved = std::make_shared<Saved>();
  saved->file = writer.backing();
  saved->slice = writer.put(value);
  writer.values.insert(identity, saved);
  writer.pins.append(value);
  value.clear();
}
} // namespace SessionCache
