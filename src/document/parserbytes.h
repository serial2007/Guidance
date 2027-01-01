#pragma once

#include <QByteArray>
#include <QStringView>

namespace Markdown {
// All MD4C passes use the same byte spelling. A broken UTF-16 unit gets
// U+FFFD in the parser copy only. The source stays intact.
class ParserBytes final {
  static constexpr bool high(unsigned c) { return 55296u<=c && c<56320u; }
  static constexpr bool low(unsigned c) { return 56320u<=c && c<57344u; }
  static constexpr unsigned scalar(unsigned c, unsigned next) {
    return high(c) && low(next) ? 65536u + 1024u*(c%1024u) + next%1024u :
           high(c) || low(c) ? 65533u : c;
  }
  static constexpr unsigned continuation(unsigned v) { return 128u + v%64u; }

  // Each write emits one scalar. No intermediate byte index is stored.
  static char *put(char *p, unsigned v) {
    if (v<128u) {
      *p++=char(v);
    } else {
      if (v<2048u) {
        *p++=char(192u+v/64u);
      } else {
        if (v<65536u) {
          *p++=char(224u+v/4096u);
        } else {
          *p++=char(240u+v/262144u);
          *p++=char(continuation(v/4096u));
        }
        *p++=char(continuation(v/64u));
      }
      *p++=char(continuation(v));
    }
    return p;
  }

public:
  static QByteArray encode(QStringView input) {
    QByteArray result;
    result.reserve(input.size());
    // A pair can start at the final unit of a batch. Leave one byte
    // beyond the three-byte BMP bound and consume the low unit here.
    constexpr qsizetype batch=1024;
    char base[3*batch+1];
    qsizetype i=0;
    while (i<input.size()) {
      const auto stop=i+qMin(batch,input.size()-i);
      auto *out=base;
      while (i<stop) {
        const auto c=input.at(i++).unicode();
        const auto next=i<input.size() ? input.at(i).unicode() : 0u;
        const auto v=scalar(c,next);
        if (high(c) && low(next)) ++i;
        out=put(out,v);
      }
      result.append(base,out-base);
    }
    return result;
  }
};
} // namespace Markdown
