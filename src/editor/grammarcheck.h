#pragma once
#include <QColor>
#include <QList>
#include <QRegularExpression>
#include <QSet>
#include <QString>
#include <algorithm>

namespace GrammarCheck {

struct Issue {
  int start = 0;
  int end = 0;
  QString message;
};

inline void addMatchIssues(QList<Issue> &issues, const QString &text,
                           const QString &pattern, const QString &message,
                           QRegularExpression::PatternOptions options =
                               QRegularExpression::NoPatternOption) {
  const QRegularExpression re(pattern, options);
  auto it = re.globalMatch(text);
  while (it.hasNext()) {
    const auto m = it.next();
    if (m.capturedLength() <= 0)
      continue;
    issues.append({int(m.capturedStart()), int(m.capturedEnd()), message});
  }
}

inline QList<Issue> check(const QString &text,
                          const QString &language = "auto") {
  QList<Issue> issues;
  if (text.trimmed().isEmpty())
    return issues;

  if (language != "en")
    addMatchIssues(issues, text, QStringLiteral("([，。！？；：、])\\1+"),
                   QStringLiteral("重复标点"));
  if (language == "zh" || language == "auto") {
    addMatchIssues(issues, text,
                   QStringLiteral("([的了是在和与及着吗呢吧啊])\\1"),
                   QStringLiteral("疑似重复用字"));
    addMatchIssues(issues, text,
                   QStringLiteral("(?:大约|大概|约)[^。！？\\n]{0,12}左右"),
                   QStringLiteral("“大约/左右”语义重复"));
    addMatchIssues(issues, text, QStringLiteral("超过[^。！？\\n]{0,12}以上"),
                   QStringLiteral("“超过/以上”语义重复"));
    addMatchIssues(
        issues, text,
        QStringLiteral("(?:原因|理由)(?:是|在于)[^。！？\\n]{0,16}造成的"),
        QStringLiteral("“原因是…造成的”句式杂糅"));
    addMatchIssues(issues, text, QStringLiteral("由于[^。！？\\n]{0,16}的结果"),
                   QStringLiteral("“由于…的结果”句式杂糅"));
    addMatchIssues(issues, text,
                   QStringLiteral("通过[^。！？\\n]{0,20}使[^。！？\\n]{0,16}"),
                   QStringLiteral("“通过…使…”可能导致主语残缺"));
  }
  if (language == "ja" || language == "auto") {
    addMatchIssues(
        issues, text,
        QStringLiteral("(見|食べ|寝|起き|来|着|出|入|生き|信じ|覚え|考え|教え|"
                       "生まれ)れ(る|た|ない|ます|ば|れば)"),
        QStringLiteral("疑似ら抜き言葉"));
    addMatchIssues(
        issues, text,
        QStringLiteral("(して|見て|知って|思って|待って|読んで|書いて)る"),
        QStringLiteral("疑似い抜き言葉（ている）"));
    addMatchIssues(issues, text, QStringLiteral("(です|ます)\\1"),
                   QStringLiteral("助动词重复"));
    addMatchIssues(issues, text, QStringLiteral("([はがをにでとものへや])\\1"),
                   QStringLiteral("疑似助词重复"));
  }
  if (language == "en" || language == "auto") {
    addMatchIssues(issues, text, QStringLiteral("\\b([A-Za-z]+)[ \\t]+\\1\\b"),
                   QStringLiteral("重复单词"),
                   QRegularExpression::CaseInsensitiveOption);
    addMatchIssues(issues, text, QStringLiteral("(?<![A-Za-z])i(?![A-Za-z])"),
                   QStringLiteral("代词 I 应大写"));
    addMatchIssues(
        issues, text,
        QStringLiteral("\\b(could|should|would|must|might)[ \\t]+of\\b"),
        QStringLiteral("情态动词后应使用 have"),
        QRegularExpression::CaseInsensitiveOption);
    addMatchIssues(
        issues, text,
        QStringLiteral(
            "\\b(he|she|it)[ "
            "\\t]+(am|are|were|have|do|don't|go|like|want|need|work|play)\\b"),
        QStringLiteral("主谓不一致"),
        QRegularExpression::CaseInsensitiveOption);
    addMatchIssues(issues, text,
                   QStringLiteral("\\b(they|we|you)[ \\t]+(is|was|has|does)\\b"),
                   QStringLiteral("主谓不一致"),
                   QRegularExpression::CaseInsensitiveOption);
    addMatchIssues(issues, text, QStringLiteral("\\bI[ \\t]+(is|are|has)\\b"),
                   QStringLiteral("主谓不一致"));
    addMatchIssues(issues, text,
                   QStringLiteral("(?<=[A-Za-z])[,;:](?=[A-Za-z])"),
                   QStringLiteral("英文标点后缺少空格"));
    addMatchIssues(issues, text, QStringLiteral("(?<=\\w)[ \\t]+(?=[,.;:!?])"),
                   QStringLiteral("标点前存在多余空格"));

    // a/an article check with common exceptions.
    {
      static const QSet<QString> vowelSoundExceptions{
          "hour",  "hourly", "honest", "honesty",
          "honor", "honour", "heir",   "heirloom"};
      static const QSet<QString> consonantSoundVowels{
          "user",   "users",   "university", "universal", "unique",   "unit",
          "united", "useful",  "usual",      "usually",   "european", "one",
          "once",   "uniform", "union",      "utility",   "utopia"};
      const QRegularExpression re(
          QStringLiteral("\\b(a|an)[ \\t]+([A-Za-z][A-Za-z'-]*)"),
          QRegularExpression::CaseInsensitiveOption);
      auto it = re.globalMatch(text);
      while (it.hasNext()) {
        const auto m = it.next();
        const QString article = m.captured(1).toLower();
        const QString word = m.captured(2).toLower();
        if (word.isEmpty())
          continue;
        const bool startsVowel = QStringLiteral("aeiou").contains(word.at(0));
        const bool needAn =
            vowelSoundExceptions.contains(word) ||
            (startsVowel && !consonantSoundVowels.contains(word));
        if ((article == "a" && needAn) || (article == "an" && !needAn)) {
          issues.append({int(m.capturedStart()), int(m.capturedEnd()),
                         needAn ? QStringLiteral("此处应使用 an")
                                : QStringLiteral("此处应使用 a")});
        }
      }
    }
  }
  // Bracket matching per line.
  const QStringList lines = text.split('\n');
  int lineOffset = 0;
  const QString opens = QStringLiteral("([{（【「『");
  const QString closes = QStringLiteral(")]}）】」』");
  for (const QString &line : lines) {
    QList<int> stack;
    QList<QChar> openChars;
    for (int i = 0; i < line.size(); ++i) {
      const QChar ch = line.at(i);
      const int oi = opens.indexOf(ch);
      const int ci = closes.indexOf(ch);
      if (oi >= 0) {
        stack.append(i);
        openChars.append(ch);
      } else if (ci >= 0) {
        if (stack.isEmpty()) {
          issues.append({lineOffset + i, lineOffset + i + 1,
                         QStringLiteral("括号不匹配")});
        } else {
          const QString pairs = QStringLiteral("()[]{}（）【】「」『』");
          const QChar open = openChars.last();
          const int pairIndex = pairs.indexOf(open);
          const QChar expectedClose =
              pairIndex >= 0 && pairIndex + 1 < pairs.size()
                  ? pairs.at(pairIndex + 1)
                  : QChar();
          if (ch == expectedClose) {
            stack.removeLast();
            openChars.removeLast();
          } else {
            issues.append({lineOffset + i, lineOffset + i + 1,
                           QStringLiteral("括号不匹配")});
          }
        }
      }
    }
    for (int openPos : stack)
      issues.append({lineOffset + openPos, lineOffset + openPos + 1,
                     QStringLiteral("括号未闭合")});
    lineOffset += line.size() + 1;
  }

  std::sort(issues.begin(), issues.end(), [](const Issue &a, const Issue &b) {
    return a.start == b.start ? a.end < b.end : a.start < b.start;
  });
  return issues;
}

} // namespace GrammarCheck
