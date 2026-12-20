#pragma once
#include "document/document.h"
#include "document/formula.h"

namespace SourceStyles {

// Keep legacy table geometry on the surviving table during source edits.
inline QString remapLegacyTables(QString text, const SourceFormat::Origins &origins) {
  if (!origins.text.contains("<!--guidance-tables:"))
    return text;
  static const QRegularExpression footer(R"(<!--guidance-tables:(\[[^\n]*\])-->\s*$)");
  const auto m = footer.match(text);
  if (!m.hasMatch())
    return text;
  const int original = origins.original(m.capturedStart());
  if (original < 0 || QStringView(origins.text).mid(original, m.capturedLength()) != m.capturedView())
    return text;
  const auto old = QJsonDocument::fromJson(m.captured(1).toUtf8()).array();
  const auto before = SourceFormat::tableStarts(origins.text);
  if (old.size() != before.size())
    return text;
  QHash<int, QJsonValue> styles;
  for (int i = 0; i < before.size(); ++i)
    styles.insert(before[i], old.at(i));
  QJsonArray next;
  for (const int pos : SourceFormat::tableStarts(text))
    next.append(styles.value(origins.original(pos)));
  if (next == old)
    return text;
  if (next.isEmpty())
    text.remove(m.capturedStart(), m.capturedLength());
  else
    text.replace(m.capturedStart(1), m.capturedLength(1),
                 QString::fromUtf8(QJsonDocument(next).toJson(QJsonDocument::Compact)));
  return text;
}

// Map rendered characters back to their source. Match blocks in order,
// skipping Markdown delimiters, blank lines and table separators. Never
// use a nearest line number as a fallback for an unmatched passage.
template<class Map>
QVector<int> offsets(QTextDocument *doc, const Map &map) {
  QVector<int> result(doc->characterCount(), -1);
  int pos = 0;
  for (auto b = doc->begin(); b.isValid(); b = b.next()) {
    const auto text = b.text();
    if (text.isEmpty())
      continue;
    // Keep literal underscores and asterisks. Skip Markdown delimiters
    // only when they are absent from the actual rendered text.
    while (pos < map.plain.size() && map.plain[pos] == '\n')
      ++pos;
    int i = 0;
    while (pos < map.plain.size() && i < text.size()) {
      const auto ch = map.plain[pos];
      if (ch == text[i] || (ch.isSpace() && text[i].isSpace())) {
        result[b.position() + i] = map.sourceStart[pos];
        ++i;
      } else if (ch == '\n' && i > 0) {
        break;
      } else if (ch == '|' && QTextCursor(b).currentTable()) {
        // The Markdown alignment row has no corresponding cell.
        if (pos == 0 || map.plain[pos - 1] == '\n') {
          static const QRegularExpression separator(R"(\G\|[ \t:|-]*-[ \t:|-]*(?:\n|$))");
          const auto m = separator.match(map.plain, pos);
          if (m.hasMatch()) {
            pos = m.capturedEnd();
            continue;
          }
        }
      } else if (!ch.isSpace() && !QStringLiteral("*_~").contains(ch)) {
        // A rule or other non-rendered structure can precede a block.
        const int next = map.plain.indexOf('\n', pos);
        if (next < 0 || i > 0)
          break;
        pos = next + 1;
        continue;
      }
      ++pos;
    }
  }
  return result;
}

// Compare the cache to the original source, not to a list of toolbar
// options. Source edits (including removal of a property) take priority.
template<class Format>
Format difference(const Format &cached, const Format &original, const Format &current) {
  Format result;
  const auto properties = cached.properties();
  for (auto it = properties.cbegin(); it != properties.cend(); ++it) {
    const int key = it.key();
    if (key == QTextFormat::ObjectIndex || key == QTextFormat::ObjectType ||
        key == QTextFormat::IsAnchor || key == QTextFormat::AnchorHref ||
        key == QTextFormat::AnchorName || key == QTextFormat::TextToolTip ||
        key == QTextFormat::TableCellRowSpan || key == QTextFormat::TableCellColumnSpan ||
        key == Ruby::Group || key == Ruby::Reading || key == Ruby::Generated ||
        key == BlockMeta::HardBreak || key == QTextFormat::BlockMarker)
      continue;
    if (original.property(key) != it.value() && current.property(key) == original.property(key))
      result.setProperty(key, it.value());
  }
  return result;
}

struct Position { int cached = -1, parsed = -1; };
template<class Previous>
bool restoreMapped(QTextDocument *doc, QTextDocument &old, QTextDocument *original, Previous previous) {
  bool restored = false;
  QTextCursor edit(doc);
  edit.beginEditBlock();
  for (auto b = doc->begin(); b.isValid(); b = b.next()) {
    bool paragraph = false;
    const int end = b.position() + b.length() - 1;
    for (int pos = b.position(); pos < end;) {
      const auto [prev, base] = previous(pos);
      if (prev < 0 || base < 0 || doc->characterAt(pos) != old.characterAt(prev) ||
          doc->characterAt(pos) != original->characterAt(base)) {
        ++pos;
        continue;
      }
      const auto block = old.findBlock(prev);
      const auto sourceBlock = original->findBlock(base);
      if (!paragraph && !Markdown::code(b) && !Markdown::code(block) &&
          b.blockFormat().headingLevel() == block.blockFormat().headingLevel() &&
          bool(b.textList()) == bool(block.textList()) &&
          bool(QTextCursor(b).currentTable()) == bool(QTextCursor(block).currentTable())) {
        paragraph = true;
        const auto layout = difference(LayoutMeta::logicalSpacing(block.blockFormat()),
                                       sourceBlock.blockFormat(), b.blockFormat());
        if (!layout.isEmpty()) {
          QTextCursor(b).mergeBlockFormat(layout);
          restored = true;
        }
        auto *table = QTextCursor(b).currentTable();
        auto *cachedTable = QTextCursor(block).currentTable();
        auto *sourceTable = QTextCursor(sourceBlock).currentTable();
        if (table && cachedTable && sourceTable) {
          auto target = table->cellAt(pos);
          const auto style = difference(cachedTable->cellAt(prev).format(),
                                        sourceTable->cellAt(base).format(), target.format());
          if (!style.isEmpty()) {
            auto cf = target.format();
            cf.merge(style);
            target.setFormat(cf);
            restored = true;
          }
        }
      }
      QTextCursor before(block), plain(sourceBlock);
      before.setPosition(prev + 1);
      plain.setPosition(base + 1);
      edit.setPosition(pos + 1);
      const auto cached = before.charFormat(), parsed = plain.charFormat(), target = edit.charFormat();
      int last = pos + 1;
      while (last < end) {
        const auto next = previous(last);
        if (next.cached != prev + last - pos || next.parsed != base + last - pos ||
            doc->characterAt(last) != old.characterAt(next.cached))
          break;
        before.setPosition(prev + last - pos + 1);
        plain.setPosition(next.parsed + 1);
        edit.setPosition(last + 1);
        if (before.charFormat() != cached || plain.charFormat() != parsed || edit.charFormat() != target)
          break;
        ++last;
      }
      if (!Markdown::code(b) && !Markdown::code(block) &&
          cached.fontFixedPitch() == target.fontFixedPitch() && cached.isAnchor() == target.isAnchor() &&
          cached.isImageFormat() == target.isImageFormat() &&
          (!cached.isImageFormat() || cached.toImageFormat().name() == target.toImageFormat().name())) {
        const auto format = difference(cached, parsed, target);
        if (!format.isEmpty()) {
          edit.setPosition(pos);
          edit.setPosition(last, QTextCursor::KeepAnchor);
          edit.mergeCharFormat(format);
          restored = true;
        }
      }
      pos = last;
    }
  }
  edit.endEditBlock();
  return restored;
}

template<class Map>
bool restore(QTextDocument *doc, const Map &current, const SourceFormat::Origins &origins,
             const Map &baseline, QTextDocument *original) {
  QTextDocument old;
  old.setUndoRedoEnabled(false);
  old.setDefaultFont(doc->defaultFont());
  if (!RichDocument::read(&old, origins.rich))
    return false;
  const auto from = offsets(&old, baseline);
  const auto raw = offsets(original, baseline);
  const auto to = offsets(doc, current);
  QVector<Position> at(origins.text.size());
  for (int i = 0; i < from.size(); ++i)
    if (from[i] >= 0)
      at[from[i]].cached = i;
  for (int i = 0; i < raw.size(); ++i)
    if (raw[i] >= 0)
      at[raw[i]].parsed = i;
  return restoreMapped(doc, old, original, [&](int pos) {
    return at.value(origins.original(to[pos]));
  });
}
} // namespace SourceStyles
