#include "document/edit.h"
#include "document/legacyfooter.h"
#include "document/formula.h"

namespace {
// Validate JSON once, then keep the original spelling of each field.
// A comma belongs to the array only at depth zero outside a string.
// Do not round-trip numbers, whitespace or escapes through QJsonValue.
struct FieldScanner {
  enum class Mode { Outside, Quoted, Escaped };
  Mode mode = Mode::Outside;
  qsizetype depth = 0;
  constexpr bool separator(char16_t ch) const {
    return mode == Mode::Outside && depth == 0 && ch == u',';
  }
  constexpr bool advance(char16_t ch) {
    if (mode == Mode::Escaped) mode = Mode::Quoted;
    else if (mode == Mode::Quoted) {
      if (ch == u'\\') mode = Mode::Escaped;
      else if (ch == u'"') mode = Mode::Outside;
    } else if (ch == u'"') mode = Mode::Quoted;
    else if (ch == u'[' || ch == u'{') ++depth;
    else if (ch == u']' || ch == u'}') {
      if (!depth) return false;
      --depth;
    }
    return true;
  }
};
QList<SourceEdit::Grant> fields(QStringView text, qsizetype expected) {
  const auto data = QJsonDocument::fromJson(text.toUtf8());
  if (!expected || !data.isArray() || data.array().size()!=expected) return {};
  QList<SourceEdit::Grant> result;
  result.reserve(expected);
  FieldScanner scanner;
  qsizetype start=1;
  const qsizetype end=text.size()-1;
  for (qsizetype i=start; i<end; ++i) {
    const auto ch=text[i].unicode();
    if (scanner.separator(ch)) {
      result.append({start,i});
      start=i+1;
    }
    if (!scanner.advance(ch)) return {};
  }
  // The observed JSON count cannot certify raw UTF-16 boundaries.
  if (scanner.mode != FieldScanner::Mode::Outside || scanner.depth != 0) return {};
  result.append({start,end});
  return result.size()==expected ? result : QList<SourceEdit::Grant>{};
}
} // namespace

// Positional metadata belongs to its old source occurrence. Each surviving
// field is a retained run. Only separators, new defaults and removed owners
// are edited, through the same checked source writer as the initiating edit.
QString SourceEdit::Edit::reconcileOwners(QString text) {
  using Footer=SourceFormat::LegacyFooter;
  const auto footer=Footer::find(text);
  if (!footer) return text;
  const int original=Ownership::original(applied,footer->first,footer->past-footer->first);
  if (original<0) return text;
  const auto prior=Footer::locate(read(),footer->kind);
  if (!prior || prior->first!=original || prior->token(read())!=footer->token(text)) return text;
  const bool formulas=footer->kind==Footer::Kind::Formulas;
  auto starts = [&](const QString &body) {
    if (!formulas) return SourceFormat::tableStarts(body);
    QList<Formula::MarkdownSource> items;
    QString masked;
    Formula::maskMarkdown(body, items, masked);
    QList<int> positions;
    for (const auto &item : items) positions.append(item.start);
    return positions;
  };
  const auto before = starts(read().left(prior->bodyEnd));
  const auto records = fields(footer->array(text),before.size());
  if (records.isEmpty()) return text;
  const auto after = starts(text.left(footer->bodyEnd));

  RangeBuilder<> output(text);
  auto updated = spelling;
  QList<TextDiff::Change> written;
  GapWriter writer(text,updated,written,output);
  if (after.isEmpty()) {
    if (!writer.append({footer->first,footer->past},{})) return text;
  } else {
    const int base=int(footer->arrayFirst);
    qsizetype copied=base+1;
    QString pending;
    auto flush = [&](qsizetype end) {
      if (end<copied) return false;
      if (QStringView(text).sliced(copied,end-copied)!=pending &&
          !writer.append({copied,end},pending)) return false;
      pending.clear();
      return true;
    };
    bool first=true;
    for (const int pos : after) {
      if (!first) pending+=u',';
      first=false;
      const auto field=Ownership::inherit(before,records,applied,pos,Grant{-1,-1});
      if (field.first<0) {
        pending+=QStringLiteral("null");
      } else {
        if (!flush(base+field.first)) return text;
        copied=base+field.last;
      }
    }
    if (!flush(footer->arrayPast-1)) return text;
  }
  if (written.isEmpty()) return text;
  auto result=std::move(output).commit();
  if (!result) return text;
  spelling=std::move(updated);
  return std::move(*result);
}
