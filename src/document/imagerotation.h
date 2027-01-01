#pragma once
#include <QString>
#include <QStringView>
#include <QUrl>
#include <cmath>
#include <limits>

namespace ImageMeta {
// The raw title prefix distinguishes an authored metadata record from
// the user's literal text. Only the known record separators are syntax.
struct RotationRecord final {
  static constexpr QStringView prefix=u"guidance:rotate=";
  static constexpr QStringView caption=u";title=";
  static constexpr QStringView original=u";original=";
  static bool asset(QStringView ref) {
    if (!ref.startsWith(u"assets/") || ref.size()<=7) return false;
    const auto leaf=ref.sliced(7);
    if (leaf==u"." || leaf==u"..") return false;
    for (auto c:leaf)
      if (c==u'/' || c==u'\\' || c==u':' || c==u'?' || c==u'#' || c.isNull()) return false;
    const auto path=QUrl(ref.toString()).path(QUrl::FullyDecoded);
    return path.startsWith(u"assets/") && path.lastIndexOf(u'/')==6 &&
           !path.contains(u'\\') && !path.contains(QChar::Null) &&
           path!=u"assets/." && path!=u"assets/..";
  }
  static bool usable(double angle,QStringView ref) {
    return std::isfinite(angle) && angle!=0 && std::abs(angle)<=360 && asset(ref);
  }
  // Encode UTF-16 units directly. The enclosing Markdown title writer
  // takes care of quotes, bars and line endings exactly once.
  static QString quote(QStringView text) {
    QString result;
    for (const auto c:text) {
      if (c==u'%') result+="%25";
      else if (c==u';') result+="%3B";
      else if (c==u' ') result+="%20";
      else if (c==u'"') result+="%22";
      else result+=c;
    }
    return result;
  }
  static QString unquote(QStringView text) {
    QString result;
    for (qsizetype i=0;i<text.size();) {
      if (text[i]!=u'%') { result+=text[i++]; continue; }
      const auto tail=text.sliced(i);
      if (tail.startsWith(u"%25")) result+=u'%';
      else if (tail.startsWith(u"%3B")) result+=u';';
      else if (tail.startsWith(u"%20")) result+=u' ';
      else if (tail.startsWith(u"%22")) result+=u'"';
      else return QUrl::fromPercentEncoding(text.toUtf8()); // legacy UTF-8 fields
      i+=3;
    }
    return result;
  }
  static QString write(double angle,QStringView title,QStringView ref) {
    auto number=QString::number(angle);
    if (number.toDouble()!=angle)
      number=QString::number(angle,'g',std::numeric_limits<double>::max_digits10);
    QString out=prefix.toString()+number;
    if (!title.isEmpty()) out+=caption.toString()+quote(title);
    return out+original.toString()+quote(ref);
  }
  QString title,ref;
  double angle=0;
  bool read(QStringView value) {
    if (!value.startsWith(prefix)) return false;
    const auto split=value.indexOf(u';',prefix.size());
    if (split<0) return false;
    bool ok=false;
    const auto degrees=value.sliced(prefix.size(),split-prefix.size()).toDouble(&ok);
    if (!ok) return false;
    auto rest=value.sliced(split);
    QString text;
    if (rest.startsWith(caption)) {
      const auto end=rest.indexOf(u';',caption.size());
      if (end<0) return false;
      text=unquote(rest.sliced(caption.size(),end-caption.size()));
      rest=rest.sliced(end);
    }
    if (!rest.startsWith(original)) return false;
    const auto raw=rest.sliced(original.size());
    if (raw.contains(u';')) return false;
    const auto name=unquote(raw);
    if (!usable(degrees,name)) return false;
    title=text;
    ref=name;
    angle=degrees;
    return true;
  }
};
} // namespace ImageMeta
