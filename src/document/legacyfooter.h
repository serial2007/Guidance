#pragma once
#include <QStringView>
#include <optional>

namespace SourceFormat {
// Read-only compatibility with positional metadata. All offsets are
// relative to the untouched string. The separator before a footer is
// outside its edit grant, but is excluded from the reader's body.
struct LegacyFooter {
  enum class Kind { Formulas, Tables };
  Kind kind;
  qsizetype bodyEnd, first, arrayFirst, arrayPast, past;

  QStringView array(QStringView text) const { return text.sliced(arrayFirst,arrayPast-arrayFirst); }
  QStringView token(QStringView text) const { return text.sliced(first,past-first); }

  static std::optional<LegacyFooter> locate(QStringView text,Kind kind) {
    constexpr QStringView formula=u"<!--guidance-formulas:[";
    constexpr QStringView table=u"<!--guidance-tables:[";
    constexpr QStringView suffix=u"]-->";
    const bool math=kind==Kind::Formulas;
    qsizetype end=text.size();
    if (math && end && text[end-1]==u'\n') {
      --end;
      if (end && text[end-1]==u'\r') --end;
    }
    while (end) {
      const auto c=text[end-1].unicode();
      if (c!=32 && c!=9 && (math || c<10 || c>13)) break;
      --end;
    }
    if (!text.first(end).endsWith(suffix)) return {};
    const auto head=math ? formula : table;
    const auto line=text.first(end).lastIndexOf(u'\n')+1;
    const auto payload=text.sliced(line,end-line-suffix.size());
    const auto at=payload.indexOf(head);
    if (at<0 || (math && (!line || at || payload.contains(u'\r')))) return {};
    const auto first=line+at;
    auto body=first;
    if (math) {
      --body;
      if (body && text[body-1]==u'\r') --body;
    } else {
      while (body && text[body-1]==u'\n') --body;
    }
    return LegacyFooter{kind,body,first,first+head.size()-1,end-suffix.size()+1,end};
  }
  static std::optional<LegacyFooter> find(QStringView text) {
    if (auto math=locate(text,Kind::Formulas)) return math;
    return locate(text,Kind::Tables);
  }
};
} // namespace SourceFormat
