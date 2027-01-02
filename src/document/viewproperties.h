#pragma once

#include <QTextDocument>
#include <QVariant>

namespace Formula {
inline constexpr char FullHeightInline[] = "guidanceFullHeightInline";
}

// These values determine how the document is interpreted on screen.
// Pending work, resources and other document-private state stay local.
struct DocumentViewProperties final {
  inline static constexpr char Zoom[] = "guidanceZoomFactor";
  inline static constexpr char Base[] = "guidanceBasePoints";
  inline static constexpr const char *keys[] = {Zoom, Base, Formula::FullHeightInline};

  static void copy(const QTextDocument *source, QTextDocument *target) {
    for (const char *key : keys)
      target->setProperty(key, source->property(key));
  }

  static bool same(const QTextDocument *source, const QTextDocument *target) {
    for (const char *key : keys)
      if (source->property(key) != target->property(key))
        return false;
    return true;
  }
};
