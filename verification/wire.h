#pragma once
#include <QString>
#include <QUrl>

namespace GuidanceObservation {
// The logical file payload and the context used to resolve relative links.
struct Wire final {
  QString text;
  QString rich;
  QUrl base;
};
}
