#include "document/edit.h"
#include "document/formula.h"

// Positional style records depend on the identity of their owners. Keep
// the exact suffix until an owner is added or removed. Record only the
// dependent metadata edits, never an export of the surrounding document.
QString SourceEdit::Edit::reconcileOwners(QString text) {
  static const QRegularExpression footer(
      R"(<!--guidance-(tables|formulas):(\[[^\n]*\])-->\s*$)");
  const auto m = footer.match(text);
  if (!m.hasMatch())
    return text;
  const int original = Ownership::original(applied, m.capturedStart());
  if (original < 0 || QStringView(read()).mid(original, m.capturedLength()) != m.capturedView())
    return text;
  const bool formulas = m.capturedView(1) == u"formulas";
  auto starts = [&](const QString &body) {
    if (!formulas)
      return SourceFormat::tableStarts(body);
    QList<Formula::MarkdownSource> items;
    QString masked;
    Formula::maskMarkdown(body, items, masked);
    QList<int> positions;
    for (const auto &item : items)
      positions.append(item.start);
    return positions;
  };
  const auto old = QJsonDocument::fromJson(m.captured(2).toUtf8()).array();
  const auto before = starts(read().left(original));
  if (old.size() != before.size())
    return text;
  QJsonArray next;
  for (const int pos : starts(text.left(m.capturedStart())))
    next.append(Ownership::inherit(before, old, applied, pos, QJsonValue(QJsonValue::Null)));
  if (next == old)
    return text;
  const int group = next.isEmpty() ? 0 : 2;
  const auto json = next.isEmpty() ? QString() : QString::fromUtf8(QJsonDocument(next).toJson(QJsonDocument::Compact));
  const int start = m.capturedStart(group), length = m.capturedLength(group);
  if (!spelling.replace(start, length, json)) return text;
  text.replace(start, length, json);
  return text;
}
