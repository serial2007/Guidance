#pragma once
#include "document/imagelabelkernel.h"
#include "document/markdown.h"

namespace Markdown {
// Only an uninterrupted run of source text may carry a sizing suffix.
// Entity values belong to the label even when they spell that suffix.
class ImageLabel final {
  QString value;
  qsizetype marker=-1;

  static int number(QStringView digits) {
    if (!ImageLabelKernel::validWidth(digits.size())) return 0;
    int result=0;
    for (auto ch:digits) {
      if (!ImageLabelKernel::digit(ch.unicode())) return 0;
      result=10*result+ch.unicode()-48;
    }
    return int(ImageLabelKernel::bounded(result));
  }

  static QSize dimensions(QStringView suffix) {
    if (suffix.startsWith(u'|')) suffix=suffix.sliced(1);
    else if (suffix.startsWith(u";size=")) suffix=suffix.sliced(6);
    else return {};
    const auto x=suffix.indexOf(u'x');
    if (x<0) return {number(suffix),0};
    const int height=number(suffix.sliced(x+1));
    return height ? QSize(number(suffix.first(x)),height) : QSize();
  }

public:
  void append(QStringView part,bool literal) {
    if (!literal) marker=-1;
    else for (qsizetype i=0; i<part.size(); ++i)
      if (ImageLabelKernel::delimiter(part.at(i).unicode())) marker=value.size()+i;
    value+=part;
  }
  void finish(QTextImageFormat &image) {
    if (marker>=0) {
      const auto size=dimensions(QStringView(value).sliced(marker));
      if (size.width()>0) {
        image.setWidth(size.width());
        if (size.height()>0) image.setHeight(size.height());
        image.setProperty(ImageMeta::ExplicitSize,size.height()>0 ? 2 : 1);
        value.truncate(marker);
      }
    }
    image.setProperty(QTextFormat::ImageAltText,value);
    value.clear();
    marker=-1;
  }
};
} // namespace Markdown
