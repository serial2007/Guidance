#pragma once
#include "document/sourceformat.h"
#include "document/textdiff.h"
#include <optional>

namespace SourceEdit {
// A view and its original source can spell the same content differently.
// Carry each unchanged span of the original across edits to that view.
// All offsets are measured from the same pre-edit string.
inline QString project(const QString &source, const QString &before, const QString &after,
                       const QList<TextDiff::Change> &edits) {
  if (before == after)
    return source;
  if (source == before || after.isEmpty())
    return after;
  const auto spelling = TextDiff::changes(before, source);
  QString result;
  result.reserve(after.size());
  auto edit = edits.cbegin();
  int offset = 0, copied = 0;
  for (const auto &span : spelling) {
    while (edit != edits.cend() && edit->before + edit->removed <= span.before) {
      offset = edit->after + edit->added - edit->before - edit->removed;
      ++edit;
    }
    if (edit != edits.cend() && edit->before < span.before + span.removed)
      continue;
    const int start = span.before + offset;
    result += QStringView(after).sliced(copied, start - copied);
    result += QStringView(source).sliced(span.after, span.added);
    copied = start + span.removed;
  }
  result += QStringView(after).sliced(copied);
  return result;
}

struct Baseline {
  QString exported;
  SourceFormat::Origins visible;

  void reset(QString text, QString output) {
    visible.text = std::move(text);
    visible.runs = {{0, 0, int(visible.text.size())}};
    exported = std::move(output);
  }

  // Anchor the diff at the exact UTF-16 ranges that survived Qt's changes.
  // This distinguishes repeated text even inside a single paragraph.
  QList<TextDiff::Change> edits(const QString &text) const {
    QList<TextDiff::Change> result;
    int x = 0, y = 0;
    auto gap = [&](int toX, int toY) {
      if (toX == x && toY == y)
        return;
      for (auto c : TextDiff::changes(QStringView(visible.text).sliced(x, toX - x),
                                      QStringView(text).sliced(y, toY - y))) {
        c.before += x;
        c.after += y;
        result.append(c);
      }
    };
    for (const auto &run : visible.runs) {
      if (run.start + run.length > text.size() ||
          QStringView(text).sliced(run.start, run.length) != QStringView(visible.text).sliced(run.original, run.length))
        return TextDiff::changes(visible.text, text);
      gap(run.original, run.start);
      x = run.original + run.length;
      y = run.start + run.length;
    }
    gap(visible.text.size(), text.size());
    return result;
  }

  // Map only visible characters. A raw diff against Markdown can place
  // a letter inside an HTML attribute, a URL or a formula.
  std::optional<QString> splice(const QString &source, const QString &text,
                                const SourceFormat::CursorMap &map,
                                const QList<TextDiff::Change> &delta, bool right) const {
    const auto gaps = TextDiff::changes(visible.text, map.plain);
    auto gap = gaps.cbegin();
    int offset = 0;
    auto locate = [&](int pos) -> int {
      if (pos < 0 || pos >= visible.text.size())
        return -1;
      while (gap != gaps.cend() && gap->before + gap->removed <= pos) {
        offset = gap->after + gap->added - gap->before - gap->removed;
        ++gap;
      }
      return gap != gaps.cend() && gap->before <= pos ? -1 : map.sourceStart.at(pos + offset);
    };
    QString result;
    result.reserve(source.size());
    int copied = 0;
    for (const auto &c : delta) {
      const int left = locate(c.before - 1);
      const int next = locate(c.before);
      int start = next;
      if (!c.removed && (next < 0 || (!right && left >= 0)))
        start = left < 0 ? -1 : left + 1;
      if (start < copied || (c.removed && (locate(c.before + c.removed - 1) != start + c.removed - 1 ||
          QStringView(source).mid(start, c.removed) != QStringView(visible.text).mid(c.before, c.removed))))
        return {};
      result += QStringView(source).sliced(copied, start - copied);
      result += QStringView(text).sliced(c.after, c.added);
      copied = start + c.removed;
    }
    result += QStringView(source).sliced(copied);
    return result;
  }

  template<class Map, class Verify>
  QString apply(const QString &source, const QString &text, const QString &output,
                Map mapSource, Verify verify) const {
    if (output == exported)
      return source;
    if (source == exported || output.isEmpty())
      return output;
    // Text changes may span multiple disjoint runs, even within one word.
    // Replay them on the original only if the result renders as edited.
    if (visible.text != text) {
      const auto delta = edits(text);
      const auto map = mapSource(source);
      const auto left = splice(source, text, map, delta, false);
      if (left && verify(*left))
        return *left;
      const auto right = splice(source, text, map, delta, true);
      if (right && right != left && verify(*right))
        return *right;
    }
    // Formatting and structural edits also change the markup. Compare
    // exports in the same representation and validate before using a merge.
    const auto merged = project(source, exported, output, TextDiff::changes(exported, output));
    // The importer tolerates orphan tags for display. Do not mistake
    // that recovery for a valid source edit when merging formatting.
    return merged != output && SourceFormat::balancedStyles(merged) && verify(merged) ? merged : output;
  }
};
} // namespace SourceEdit
