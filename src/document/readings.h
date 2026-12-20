#pragma once
#include <QTextCursor>

namespace Readings {
enum class Language { Auto, Chinese, Japanese };
enum Category { Han = 1, Latin = 2, Digit = 4, Symbol = 8, Hiragana = 16, Katakana = 32, Other = 64 };
enum class Action { Add, Replace, Clear, Typed };

bool affectsReading(QStringView text);
bool annotate(const QTextCursor &selection, Language language, Action action, int categories = Han);
} // namespace Readings
