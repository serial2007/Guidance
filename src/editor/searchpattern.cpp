#include "editor/searchpattern.h"
#include <QHash>
#include <memory>
#include <unicode/translit.h>
#include <unicode/uniset.h>

// Build equivalence classes once, including many-to-one mappings such as
// 發/髮/发. Never transliterate the document or change its UTF-16 offsets.
static const QHash<char32_t, QString> &hanClasses() {
  static const auto classes = [] {
    QHash<char32_t, QString> result;
    UErrorCode status = U_ZERO_ERROR;
    std::unique_ptr<icu::Transliterator> simplify(
        icu::Transliterator::createInstance("Traditional-Simplified", UTRANS_FORWARD, status));
    if (U_FAILURE(status) || !simplify)
      return result;
    icu::UnicodeSet sources;
    simplify->getSourceSet(sources);
    QHash<char32_t, QString> groups;
    for (int i = 0; i < sources.getRangeCount(); ++i) {
      for (UChar32 ch = sources.getRangeStart(i); ch <= sources.getRangeEnd(i); ++ch) {
        icu::UnicodeString converted(ch);
        simplify->transliterate(converted);
        const char32_t key = converted.char32At(0);
        if (converted.countChar32() != 1 || key == char32_t(ch) ||
            QChar::script(ch) != QChar::Script_Han || QChar::script(key) != QChar::Script_Han)
          continue;
        auto &group = groups[key];
        if (group.isEmpty())
          group += QChar::fromUcs4(key);
        group += QChar::fromUcs4(ch);
      }
    }
    for (const auto &group : std::as_const(groups))
      for (auto ch : group.toUcs4())
        result.insert(ch, group);
    return result;
  }();
  return classes;
}

char32_t SearchPattern::foldHan(char32_t ch) {
  const auto &classes = hanClasses();
  const auto it = classes.constFind(ch);
  if (it == classes.cend())
    return ch;
  const auto &group = it.value();
  return group.at(0).isHighSurrogate() ? QChar::surrogateToUcs4(group.at(0), group.at(1))
                                       : group.at(0).unicode();
}

void SearchPattern::set(const QString &text, bool chineseVariants, bool caseSensitive) {
  if (literal == text && variants == chineseVariants &&
      flags.testFlag(QTextDocument::FindCaseSensitively) == caseSensitive)
    return;
  literal = text;
  variants = chineseVariants;
  flags.setFlag(QTextDocument::FindCaseSensitively, caseSensitive);
  expression = {};
  requiredHan.clear();
  if (!variants)
    return;
  // Only expand the query. Leave literal spans (including regex syntax)
  // escaped, and keep Qt's plain string fast path when no expansion is needed.
  QString pattern;
  int start = 0;
  for (int i = 0; i < text.size();) {
    const int at = i;
    char32_t ch = text.at(i++).unicode();
    if (QChar::isHighSurrogate(ch) && i < text.size() && text.at(i).isLowSurrogate())
      ch = QChar::surrogateToUcs4(ch, text.at(i++).unicode());
    if (QChar::script(ch) != QChar::Script_Han)
      continue;
    const auto group = hanClasses().value(ch);
    if (group.isEmpty())
      continue;
    if (requiredHan.isEmpty())
      for (char32_t member : group.toUcs4())
        requiredHan.append(QString::fromUcs4(&member, 1));
    pattern += QRegularExpression::escape(text.mid(start, at - start));
    pattern += '[' + group + ']';
    start = i;
  }
  if (!pattern.isEmpty()) {
    pattern += QRegularExpression::escape(text.mid(start));
    expression = QRegularExpression(pattern, caseSensitive ? QRegularExpression::NoPatternOption
                                                          : QRegularExpression::CaseInsensitiveOption);
    expression.optimize();
  }
}

QTextCursor SearchPattern::find(QTextDocument *doc, int from, bool backwards) const {
  auto options = flags;
  options.setFlag(QTextDocument::FindBackward, backwards);
  return expression.pattern().isEmpty() ? doc->find(literal, from, options)
                                        : doc->find(expression, from, options);
}

bool SearchPattern::contains(const QString &text) const {
  return indexIn(text) >= 0;
}
qsizetype SearchPattern::indexIn(const QString &text) const {
  return findIn(text, 0);
}

qsizetype SearchPattern::findIn(const QString &text, qsizetype from, int *length) const {
  from = qBound<qsizetype>(0, from, text.size());
  if (!expression.pattern().isEmpty()) {
    const auto hit = expression.match(text, from);
    if (!hit.hasMatch())
      return -1;
    if (length)
      *length = hit.capturedLength();
    return hit.capturedStart();
  }
  const auto pos = text.indexOf(literal, from, flags.testFlag(QTextDocument::FindCaseSensitively)
                                                  ? Qt::CaseSensitive : Qt::CaseInsensitive);
  if (pos >= 0 && length)
    *length = int(literal.size());
  return pos;
}

bool SearchPattern::matches(const QString &text) const {
  if (expression.pattern().isEmpty())
    return !text.compare(literal, flags.testFlag(QTextDocument::FindCaseSensitively)
                                     ? Qt::CaseSensitive : Qt::CaseInsensitive);
  const auto hit = expression.match(text, 0, QRegularExpression::NormalMatch,
                                    QRegularExpression::AnchorAtOffsetMatchOption);
  return hit.hasMatch() && hit.capturedLength() == text.size();
}

bool SearchPattern::mayOccurIn(const QString &body, const QString &rich) const {
  // Reject obvious misses before importing Markdown/HTML. A whole-word
  // prefilter would miss words split across formatting runs or entities.
  if (requiredHan.isEmpty() || body.contains("&#") || rich.contains("&#"))
    return true;
  for (const auto &form : requiredHan)
    if (body.contains(form) || rich.contains(form))
      return true;
  return false;
}
