#pragma once
#include <QString>

namespace Formula::TeX {
// Pure rendering: input is the authored TeX, output is a standalone vector image.
QString svg(const QString &source, bool display);
} // namespace Formula::TeX
