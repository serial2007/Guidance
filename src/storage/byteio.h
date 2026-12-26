#pragma once
#include "storage/mdstore.h"

namespace MdStore::ByteIO {
// Bound each OS request, not the document. Windows ReadFile takes a DWORD
// and the final read also probes one byte past the sampled size.
template<class Operation>
bool transfer(qint64 size, const ByteProgress &progress, Operation operation) {
  if (progress && size) progress(0, size);
  const qint64 request = progress ? 256*1024 : 8*1024*1024;
  qint64 done = 0;
  do {
    const auto chunk = qMin<qint64>(size-done, request);
    if (!operation(done, chunk)) return false;
    done += chunk;
    if (progress) progress(done, size);
  } while (done < size);
  return true;
}
inline bool write(QIODevice &file, const QByteArray &bytes, const ByteProgress &progress) {
  return transfer(bytes.size(), progress, [&](qint64 at, qint64 n) {
    return file.write(bytes.constData()+at, n) == n;
  });
}
} // namespace MdStore::ByteIO
