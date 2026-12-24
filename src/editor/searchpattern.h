#pragma once
#include <QRegularExpression>
#include <QTextCursor>
#include <QTextDocument>

// One literal query shared by the visible editor and all notebook previews.
class SearchPattern {
  QString literal;
  bool variants = false;
  QTextDocument::FindFlags flags;
  QRegularExpression expression;
  QStringList requiredHan;

public:
  static char32_t foldHan(char32_t ch);
  QString needle() const { return literal; }
  void set(const QString &text, bool chineseVariants, bool caseSensitive);
  QTextCursor find(QTextDocument *doc, int from, bool backwards = false) const;
  bool contains(const QString &text) const;
  qsizetype indexIn(const QString &text) const;
  qsizetype findIn(const QString &text, qsizetype from, int *length = nullptr) const;
  bool matches(const QString &text) const;
  bool mayOccurIn(const QString &body, const QString &rich) const;
};
