#pragma once
#include "editor/formatting.h"

// Select test inputs by glyph coverage and measured advances, independently
// of Guidance's font filter and of the platform's fixed-pitch metadata.
struct TestFonts {
  QString primary, latin, otherLatin, mono, otherMono;

  TestFonts() {
    const auto installed = QFontDatabase::families();
    auto families = QStringList{QFontInfo(QApplication::font()).family(),
                                QFontInfo(QFontDatabase::systemFont(QFontDatabase::FixedFont)).family()};
    families.append(QFontDatabase::families(QFontDatabase::SimplifiedChinese));
    families.append(installed);
    families.removeDuplicates();
    for (const auto &name : families) {
      if (!installed.contains(name) || name.contains(',') || name.contains('+') ||
          !QFontDatabase::isScalable(name))
        continue;
      QFont font(name);
      font.setPixelSize(48);
      font.setStyleStrategy(QFont::NoFontMerging);
      font.setHintingPreference(QFont::PreferNoHinting);
      const QFontMetricsF metrics(font);
      auto covers = [&](QStringView sample) {
        return std::all_of(sample.begin(), sample.end(), [&](QChar ch) {
          return metrics.inFont(ch);
        });
      };
      if (primary.isEmpty() && covers(u"中文输入滚轮")) {
        primary = name;
        continue;
      }
      if (!covers(u"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+ -=_.|{}@"))
        continue;
      const auto cell = metrics.horizontalAdvance('0');
      bool fixed = cell > 0;
      for (auto ch : QStringLiteral("ABCWiMpl! 1+_-.|{}@="))
        fixed &= qAbs(metrics.horizontalAdvance(ch) - cell) < 0.05;
      if (fixed) {
        if (mono.isEmpty())
          mono = name;
        else if (otherMono.isEmpty() || !QFontDatabase::isFixedPitch(name))
          otherMono = name;
      } else if (qAbs(metrics.horizontalAdvance('W') - metrics.horizontalAdvance('i')) > 1) {
        if (latin.isEmpty())
          latin = name;
        else if (otherLatin.isEmpty())
          otherLatin = name;
      }
      if (!primary.isEmpty() && !latin.isEmpty() && !otherLatin.isEmpty() &&
          !otherMono.isEmpty() && !QFontDatabase::isFixedPitch(otherMono))
        break;
    }
    if (mono.isEmpty() || latin.isEmpty())
      qFatal("Tests need a scalable monospace and a proportional Latin font");
    if (otherLatin.isEmpty())
      otherLatin = mono;
    if (primary.isEmpty())
      primary = otherLatin;
    if (otherMono.isEmpty())
      otherMono = mono;
  }

  void apply() const {
    preferences().setValue("fontQueue", QStringList{primary});
    preferences().setValue("englishFontOverride", latin);
    preferences().setValue("codeFont", mono);
  }
};
