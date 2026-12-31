#pragma once
#include "document/locationkernel.h"
#include <QStringView>

namespace SourceFormat {
class Location final {
public:
  enum class Syntax { Label, Target, Tag };
  // The view ends at the owning scope. Return the closing
  // unit itself, or -1 for an incomplete pair. A title may quote parens,
  // while apostrophes embedded in a URL are ordinary characters.
  static int close(QStringView text, int first, Syntax syntax) {
    using LocationKernel::Step;
    const bool html = syntax==Syntax::Tag;
    const bool target = syntax==Syntax::Target;
    const auto opening = html ? u'<' : target ? u'(' : u'[';
    const auto closing = html ? u'>' : target ? u')' : u']';
    if (first<0 || first>=text.size() || text.at(first)!=opening) return -1;
    int depth=0;
    char16_t quote=0;
    bool escaped=false;
    for (int i=first+1; i<text.size(); ++i) {
      const auto unit=text.at(i).unicode();
      // A paragraph break terminates inline syntax. An unquoted tag
      // opening cannot provide the terminator of an unfinished tag.
      if ((unit==u'\n' && text.at(i-1)==u'\n') || (html && !quote && unit==u'<')) return -1;
      const bool edge=target && !depth && (i==first+1 || text.at(i-1).isSpace());
      const bool angled=edge && unit==u'<';
      const bool quoted=(html || edge) && (unit==u'"' || unit==u'\'');
      const auto action=LocationKernel::step(unit,opening,closing,depth,quote,
                                              escaped,!html,angled || quoted,!html);
      escaped=action==Step::Escape;
      switch (action) {
      case Step::Finish: return i;
      case Step::Push: ++depth; break;
      case Step::Pop: --depth; break;
      case Step::Quote: quote=angled ? u'>' : unit; break;
      case Step::Unquote: quote=0; break;
      case Step::Skip:
      case Step::Escape: break;
      }
    }
    return -1;
  }
};
} // namespace SourceFormat
