#pragma once
#include "storage/mdstore.h"

namespace MdStore::ByteIO {
// The unobserved path still uses one OS transfer. A zero-byte read checks
// the end of the file too, in case it grew after its size was sampled.
template<class Operation>
bool transfer(qint64 size, const ByteProgress &progress, Operation operation) {
  if (!progress) return operation(0, size);
  if (size) progress(0, size);
  qint64 done = 0;
  do {
    const auto chunk = qMin<qint64>(size-done, 256*1024);
    if (!operation(done, chunk)) return false;
    done += chunk;
    progress(done, size);
  } while (done < size);
  return true;
}
inline bool write(QIODevice &file, const QByteArray &bytes, const ByteProgress &progress) {
  return transfer(bytes.size(), progress, [&](qint64 at, qint64 n) {
    return file.write(bytes.constData()+at, n) == n;
  });
}
} // namespace MdStore::ByteIO
