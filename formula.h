#pragma once
#include "formatting.h"
#include <QRegularExpression>
#include <QJSEngine>
#include <QJSValue>
#include <QSaveFile>
#include <QtWidgets>
#include <QSvgRenderer>

namespace Formula {
struct RenderResult {
  QString asset;
  double widthAt10 = 0.0;
  double heightAt10 = 0.0;
  bool tex = false;
};

inline QString storePng(const QByteArray &bytes, const QByteArray &hash,
                        const char *kind) {
  QDir dir(dataDirectory());
  if (!dir.mkpath("assets"))
    return {};
  const QString rel = QStringLiteral("assets/formula-%1-%2.png")
                          .arg(QString::fromLatin1(kind),
                               QString::fromLatin1(hash.toHex()));
  if (!dir.exists(rel)) {
    QSaveFile file(dir.filePath(rel));
    if (!file.open(QIODevice::WriteOnly) ||
        !file.setPermissions(QFileDevice::ReadOwner |
                             QFileDevice::WriteOwner) ||
        file.write(bytes) != bytes.size() || !file.commit())
      return {};
  }
  return rel;
}

inline QString mathjaxSvg(const QString &source, bool display) {
  static QHash<QString, QString> cache;
  const QString key = QString(display ? "D\n" : "I\n") + source;
  auto it = cache.constFind(key);
  if (it != cache.constEnd())
    return it.value();
  static QJSEngine *engine = nullptr;
  if (!engine) {
    engine = new QJSEngine;
    QFile bundle(QStringLiteral(":/icons/mathjax/mathjax_bundle.js"));
    if (!bundle.open(QIODevice::ReadOnly)) {
      cache.insert(key, QString());
      return {};
    }
    const QJSValue result =
        engine->evaluate(QString::fromUtf8(bundle.readAll()), "mathjax_bundle.js");
    if (result.isError())
      qWarning("MathJax init failed: %s", qPrintable(result.toString()));
  }
  const QJSValue fn =
      engine->globalObject().property(QStringLiteral("__guidanceRenderFormula"));
  QString svg;
  if (fn.isCallable()) {
    const QJSValue out =
        fn.call(QJSValueList{QJSValue(source), QJSValue(display)});
    const QString html = out.toString();
    if (!html.startsWith(QLatin1String("ERROR:"))) {
      const int start = html.indexOf(QLatin1String("<svg"));
      const int end = html.lastIndexOf(QLatin1String("</svg>"));
      if (start >= 0 && end >= start) {
        svg = html.mid(start, end - start + 6);
        static const QRegularExpression exSize(
            QStringLiteral("\\s(?:width|height)=\"[^\"]*ex\""));
        svg.remove(exSize);
      }
    }
  }
  cache.insert(key, svg);
  return svg;
}

inline QImage renderSvgImage(const QString &svg, const QSize &target,
                             const QColor &color = QColor(Qt::black)) {
  if (svg.isEmpty() || target.isEmpty())
    return {};
  QString colored = svg;
  colored.replace(QLatin1String("currentColor"), color.name());
  QSvgRenderer renderer(colored.toUtf8());
  if (!renderer.isValid())
    return {};
  QImage image(target, QImage::Format_ARGB32_Premultiplied);
  image.fill(Qt::transparent);
  QPainter painter(&image);
  painter.setRenderHint(QPainter::Antialiasing, true);
  painter.setRenderHint(QPainter::SmoothPixmapTransform, true);
  renderer.render(&painter, QRectF(QPointF(0, 0), QSizeF(target)));
  painter.end();
  return image;
}

inline QImage smoothScale(const QImage &source, const QSize &target) {
  if (source.isNull() || target.isEmpty())
    return {};
  QImage img = source.convertToFormat(QImage::Format_ARGB32_Premultiplied);
  if (img.size() == target)
    return img;
  while (img.width() > target.width() * 2 ||
         img.height() > target.height() * 2) {
    const QSize next(qMax(target.width(), (img.width() + 1) / 2),
                     qMax(target.height(), (img.height() + 1) / 2));
    if (next == img.size())
      break;
    img = img.scaled(next, Qt::IgnoreAspectRatio, Qt::SmoothTransformation);
  }
  return img.scaled(target, Qt::IgnoreAspectRatio, Qt::SmoothTransformation);
}

inline QImage displayImage(QTextDocument *doc, const QTextCharFormat &cf,
                           const QSize &target) {
  if (!FormulaMeta::isFormula(cf) || target.isEmpty())
    return {};
  const QString source =
      cf.property(FormulaMeta::Source).toString().trimmed();
  const bool display = cf.property(FormulaMeta::Display).toBool();
  const QColor color = QApplication::palette().color(QPalette::Text);
  const QString svg = mathjaxSvg(source, display);
  if (!svg.isEmpty()) {
    const QImage image = renderSvgImage(svg, target, color);
    if (!image.isNull())
      return image;
  }
  const QString asset = cf.toImageFormat().name();
  if (asset.isEmpty())
    return {};
  QString path;
  if (doc) {
    const QUrl resolved = doc->baseUrl().resolved(QUrl(asset));
    if (resolved.isLocalFile())
      path = resolved.toLocalFile();
  }
  if (path.isEmpty() || !QFile::exists(path))
    path = QDir(dataDirectory()).filePath(asset);
  const QImage master(path);
  if (master.isNull())
    return {};
  return smoothScale(master, target);
}

inline RenderResult renderAsset(const QString &source, bool display) {
  RenderResult result;
  const QString texSource = source.trimmed();
  if (texSource.isEmpty())
    return result;
  const QByteArray hash = QCryptographicHash::hash(
      QByteArray("v3\n") + (display ? "D" : "I") + '\n' + texSource.toUtf8(),
      QCryptographicHash::Sha1);
  static QHash<QByteArray, RenderResult> cache;
  auto cached = cache.constFind(hash);
  if (cached != cache.constEnd()) {
    const QString path = QDir(dataDirectory()).filePath(cached.value().asset);
    if (!cached.value().asset.isEmpty() && QFile::exists(path))
      return cached.value();
  }
  QImage master;
  const QString svg = mathjaxSvg(texSource, display);
  if (!svg.isEmpty()) {
    QSvgRenderer renderer(svg.toUtf8());
    if (renderer.isValid()) {
      const QRectF box = renderer.viewBoxF();
      if (!box.isEmpty() && box.width() > 0 && box.height() > 0) {
        result.widthAt10 = box.width() / 75.0;
        result.heightAt10 = box.height() / 75.0;
        const double scale = 12.5;
        const QSize target(
            qMax(1, qRound(result.widthAt10 * scale)),
            qMax(1, qRound(result.heightAt10 * scale)));
        const QColor ink = QApplication::palette().color(QPalette::Text);
        master = renderSvgImage(svg, target, ink);
        result.tex = true;
      }
    }
  }
  if (master.isNull() || result.widthAt10 <= 0 || result.heightAt10 <= 0) {
    QFont font(QStringLiteral("DejaVu Serif"));
    font.setItalic(true);
    font.setPixelSize(88);
    const QFontMetrics fm(font);
    const int pad = 12;
    const int w = qMax(1, fm.horizontalAdvance(texSource) + 2 * pad);
    const int h = qMax(1, fm.height() + 2 * pad);
    master = QImage(w, h, QImage::Format_ARGB32_Premultiplied);
    master.fill(Qt::transparent);
    QPainter painter(&master);
    painter.setRenderHint(QPainter::TextAntialiasing, true);
    painter.setFont(font);
    painter.setPen(QApplication::palette().color(QPalette::Text));
    painter.drawText(QRect(pad, pad, w - 2 * pad, h - 2 * pad),
                     Qt::AlignCenter, texSource);
    painter.end();
    result.widthAt10 = w / 6.0;
    result.heightAt10 = h / 6.0;
    result.tex = false;
  }
  QByteArray bytes;
  QBuffer buffer(&bytes);
  buffer.open(QIODevice::WriteOnly);
  master.save(&buffer, "PNG");
  const QString stored = storePng(bytes, hash, "m");
  if (stored.isEmpty())
    return {};
  result.asset = stored;
  cache.insert(hash, result);
  return result;
}

inline QTextImageFormat makeFormat(const QString &source, bool display,
                                   double baseFontSize, double zoomFactor) {
  const QString trimmedSource = source.trimmed();
  const RenderResult rendered = renderAsset(trimmedSource, display);
  if (rendered.asset.isEmpty())
    return {};
  QTextImageFormat format;
  format.setName(rendered.asset);
  const double baseFont = baseFontSize > 0.1 ? baseFontSize : 11.0;
  const double zoom = zoomFactor > 0.01 ? zoomFactor : 1.0;
  format.setProperty(FormulaMeta::Source, trimmedSource);
  format.setProperty(FormulaMeta::Display, display);
  format.setProperty(FormulaMeta::FontSize, baseFont);
  format.setProperty(FormulaMeta::WidthAt10, rendered.widthAt10);
  format.setProperty(FormulaMeta::HeightAt10, rendered.heightAt10);
  FormulaMeta::applyGeometry(format, zoom);
  return format;
}

struct MarkdownSource {
  QString source;
  bool display = false;
  double fontSize = 0.0;
};

inline int findUnescapedDollar(const QString &text, int from, bool doubleDollar) {
  for (int i = from; i < text.size(); ++i) {
    if (text.at(i) == '\\') {
      ++i;
      continue;
    }
    if (text.at(i) == '$') {
      if (!doubleDollar)
        return i;
      if (i + 1 < text.size() && text.at(i + 1) == '$')
        return i;
    }
    if (!doubleDollar && text.at(i) == '\n')
      return -1;
  }
  return -1;
}

inline QString formulaPlaceholder(int index) {
  return QStringLiteral("![guidance-formula-%1](guidance-formula:%1)").arg(index);
}

inline bool maskMarkdown(const QString &source, QList<MarkdownSource> &items,
                         QString &masked) {
  items.clear();
  QString out;
  out.reserve(source.size());
  int i = 0;
  bool inFence = false;
  QString fenceMarker;
  while (i < source.size()) {
    if (i == 0 || source.at(i - 1) == '\n') {
      int lineEnd = source.indexOf('\n', i);
      if (lineEnd < 0)
        lineEnd = source.size();
      QString line = source.mid(i, lineEnd - i);
      int spaces = 0;
      while (spaces < line.size() && spaces < 3 && line.at(spaces) == ' ')
        ++spaces;
      const QString lead = line.mid(spaces);
      const bool tickFence = lead.startsWith("```");
      const bool tildeFence = lead.startsWith("~~~");
      if (tickFence || tildeFence) {
        const QString marker = tickFence ? QStringLiteral("```")
                                         : QStringLiteral("~~~");
        if (!inFence) {
          inFence = true;
          fenceMarker = marker;
        } else if (lead.startsWith(fenceMarker)) {
          inFence = false;
          fenceMarker.clear();
        }
        out += source.mid(i, lineEnd - i);
        if (lineEnd < source.size()) {
          out += QLatin1Char('\n');
          i = lineEnd + 1;
        } else {
          i = lineEnd;
        }
        continue;
      }
      if (inFence) {
        out += source.mid(i, lineEnd - i);
        if (lineEnd < source.size()) {
          out += QLatin1Char('\n');
          i = lineEnd + 1;
        } else {
          i = lineEnd;
        }
        continue;
      }
    }
    const QChar ch = source.at(i);
    if (ch == '\\' && i + 1 < source.size()) {
      out += source.mid(i, 2);
      i += 2;
      continue;
    }
    if (ch == '`') {
      const int runStart = i;
      int n = 0;
      while (i < source.size() && source.at(i) == '`') {
        ++n;
        ++i;
      }
      const QString ticks(n, '`');
      const int close = source.indexOf(ticks, i);
      if (close >= 0) {
        out += source.mid(runStart, close + n - runStart);
        i = close + n;
      } else {
        out += source.mid(runStart, i - runStart);
      }
      continue;
    }
    if (ch == '$') {
      if (i + 1 < source.size() && source.at(i + 1) == '$') {
        const int close = findUnescapedDollar(source, i + 2, true);
        if (close >= 0) {
          const QString src = source.mid(i + 2, close - (i + 2)).trimmed();
          if (!src.isEmpty()) {
            const int index = items.size();
            items.append({src, true});
            int lineStart = source.lastIndexOf('\n', i);
            lineStart = lineStart < 0 ? 0 : lineStart + 1;
            const int afterClose = close + 2;
            int lineEnd = source.indexOf('\n', afterClose);
            if (lineEnd < 0)
              lineEnd = source.size();
            const QString before = source.mid(lineStart, i - lineStart);
            const QString after = source.mid(afterClose, lineEnd - afterClose);
            if (before.trimmed().isEmpty() && after.trimmed().isEmpty()) {
              while (!out.isEmpty() &&
                     (out.endsWith(' ') || out.endsWith('\t')))
                out.chop(1);
              out += formulaPlaceholder(index);
              i = lineEnd;
              if (i < source.size() && source.at(i) == '\n') {
                out += QLatin1Char('\n');
                ++i;
              }
              continue;
            }
            out += formulaPlaceholder(index);
            i = afterClose;
            continue;
          }
        }
      } else {
        const int close = findUnescapedDollar(source, i + 1, false);
        if (close > i + 1) {
          const QString src = source.mid(i + 1, close - (i + 1)).trimmed();
          if (!src.isEmpty()) {
            const int index = items.size();
            items.append({src, false});
            out += formulaPlaceholder(index);
            i = close + 1;
            continue;
          }
        }
      }
    }
    out += ch;
    ++i;
  }
  masked = out;
  return !items.isEmpty();
}

inline bool containsFormula(const QString &source) {
  QList<MarkdownSource> items;
  QString masked;
  return maskMarkdown(source, items, masked);
}

inline bool readMarkdown(
    QTextDocument *doc, const QString &source,
    const std::function<QTextCharFormat(const QString &, bool, double)> &factory) {
  QString text = source;
  QJsonArray formulaSizes;
  static const QRegularExpression metaRe(
      QStringLiteral("\\n*<!--guidance-formulas:(\\[[^\\n]*\\])-->\\s*$"));
  const auto metaMatch = metaRe.match(text);
  if (metaMatch.hasMatch()) {
    formulaSizes =
        QJsonDocument::fromJson(metaMatch.captured(1).toUtf8()).array();
    text.truncate(metaMatch.capturedStart());
  }
  QList<MarkdownSource> items;
  QString masked;
  if (!maskMarkdown(text, items, masked)) {
    Markdown::read(doc, text);
    return false;
  }
  for (int i = 0; i < items.size() && i < formulaSizes.size(); ++i)
    items[i].fontSize = formulaSizes.at(i).toDouble();
  Markdown::read(doc, masked);
  static const QRegularExpression altRe(QStringLiteral("^guidance-formula-(\\d+)$"));
  static const QRegularExpression nameRe(QStringLiteral("^guidance-formula:(\\d+)$"));
  struct Change {
    int from, to;
    QTextCharFormat format;
  };
  QList<Change> changes;
  for (auto b = doc->begin(); b.isValid(); b = b.next()) {
    if (Markdown::code(b))
      continue;
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      const auto frag = it.fragment();
      const auto cf = frag.charFormat();
      if (!cf.isImageFormat() || !factory)
        continue;
      const auto img = cf.toImageFormat();
      int index = -1;
      auto m = altRe.match(img.stringProperty(QTextFormat::ImageAltText));
      if (m.hasMatch())
        index = m.captured(1).toInt();
      else {
        m = nameRe.match(img.name());
        if (m.hasMatch())
          index = m.captured(1).toInt();
      }
      if (index < 0 || index >= items.size())
        continue;
      QTextCharFormat next = factory(items.at(index).source,
                                     items.at(index).display,
                                     items.at(index).fontSize);
      if (!next.isImageFormat() || next.toImageFormat().name().isEmpty())
        continue;
      changes.append({frag.position(), frag.position() + frag.length(), next});
    }
  }
  if (!changes.isEmpty()) {
    const bool undoWas = doc->isUndoRedoEnabled();
    doc->setUndoRedoEnabled(false);
    QTextCursor edit(doc);
    edit.beginEditBlock();
    for (const auto &change : changes) {
      edit.setPosition(change.from);
      edit.setPosition(change.to, QTextCursor::KeepAnchor);
      edit.setCharFormat(change.format);
    }
    edit.endEditBlock();
    doc->setUndoRedoEnabled(undoWas);
  }
  return true;
}

class Highlighter : public QSyntaxHighlighter {
public:
  explicit Highlighter(QTextDocument *doc) : QSyntaxHighlighter(doc) {}

protected:
  void highlightBlock(const QString &text) override {
    const bool light =
        QApplication::palette().color(QPalette::Base).lightness() > 128;
    const QColor commandColor = light ? QColor("#cf222e") : QColor("#ff7b72");
    const QColor numberColor = light ? QColor("#0550ae") : QColor("#79c0ff");
    const QColor braceColor = light ? QColor("#8250df") : QColor("#d2a8ff");
    const QColor commentColor = light ? QColor("#6e7781") : QColor("#8b949e");
    int commentPos = -1;
    for (int i = 0; i < text.size(); ++i) {
      if (text.at(i) == '%' && (i == 0 || text.at(i - 1) != '\\')) {
        commentPos = i;
        break;
      }
    }
    const int limit = commentPos < 0 ? text.size() : commentPos;
    auto apply = [&](const QRegularExpression &re, const QColor &color) {
      auto it = re.globalMatch(text);
      while (it.hasNext()) {
        const auto m = it.next();
        if (m.capturedStart() >= limit)
          continue;
        const int len = qMin(m.capturedLength(), limit - m.capturedStart());
        QTextCharFormat fmt;
        fmt.setForeground(color);
        setFormat(m.capturedStart(), len, fmt);
      }
    };
    apply(QRegularExpression(QStringLiteral("\\\\[A-Za-z]+")), commandColor);
    apply(QRegularExpression(QStringLiteral("\\b\\d+(?:\\.\\d+)?\\b")),
          numberColor);
    apply(QRegularExpression(QStringLiteral("[{}]")), braceColor);
    if (commentPos >= 0) {
      QTextCharFormat fmt;
      fmt.setForeground(commentColor);
      setFormat(commentPos, text.size() - commentPos, fmt);
    }
  }
};
} // namespace Formula
