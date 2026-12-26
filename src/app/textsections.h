#pragma once
#include <QMap>
#include <QString>
#include <QVector>

// Standalone TXT only. Offsets refer to the immutable disk snapshot. Each
// replacement owns its entire original interval (including its line ending).
// Never hand the mounted editor's version alone to the file writer.
class TextSections final {
  QString disk;
  QVector<qsizetype> cuts;
  QMap<int, QString> edits;
  int current = 0;
  QStringView original(int i) const {
    return QStringView(disk).sliced(cuts[i], cuts[i+1]-cuts[i]);
  }
public:
  bool enabled() const { return cuts.size() > 2; }
  int index() const { return current; }
  int count() const { return cuts.isEmpty() ? 0 : int(cuts.size())-1; }
  bool modified() const { return !edits.isEmpty(); }
  void reset(const QString &source, bool plain) {
    *this = {};
    if (!plain || source.size() < 4*1024*1024) return;
    constexpr qsizetype budget = 64*1024;
    cuts.append(0);
    while (source.size()-cuts.last() > budget) {
      auto end = cuts.last()+budget;
      // Keep physical lines together, including CRLF and surrogate pairs.
      while (end < source.size() && source[end-1] != u'\n' &&
             !(source[end-1] == u'\r' && source[end] != u'\n')) ++end;
      if (end == source.size()) break;
      cuts.append(end);
    }
    cuts.append(source.size());
    if (enabled()) disk = source;
  }
  QString select(int i) {
    Q_ASSERT(i >= 0 && i < count());
    current = i;
    const auto it = edits.constFind(i);
    return it == edits.cend() ? original(i).toString() : it.value();
  }
  void record(const QString &body) {
    if (original(current) == body) edits.remove(current);
    else edits.insert(current, body);
  }
  QString complete() const {
    if (!modified()) return disk;
    QString result;
    result.reserve(disk.size());
    qsizetype from = 0;
    for (auto it = edits.cbegin(); it != edits.cend(); ++it) {
      result += QStringView(disk).sliced(from, cuts[it.key()]-from);
      result += it.value();
      from = cuts[it.key()+1];
    }
    result += QStringView(disk).sliced(from);
    return result;
  }
  void saved(const QString &snapshot) {
    // Keep the same section identities for undo, even for a deleted section.
    qsizetype shift = 0;
    for (int i = 0; i < count(); ++i) {
      const auto it = edits.constFind(i);
      const auto before = shift;
      if (it != edits.cend()) shift += it.value().size() - original(i).size();
      cuts[i] += before;
    }
    cuts.last() += shift;
    Q_ASSERT(cuts.last() == snapshot.size());
    disk = snapshot;
    edits.clear();
  }
};
