#pragma once
#include "monometrics.h"
#include "rawcode.h"
#include <QtWidgets>

namespace MonoMeta {
constexpr int Cjk = QTextFormat::UserProperty + 110;
constexpr int BasePointSize = QTextFormat::UserProperty + 111;
}

namespace InlineMeta {
constexpr int FamilySet = QTextFormat::UserProperty + 50;
constexpr int Family = QTextFormat::UserProperty + 51;
constexpr int PointSize = QTextFormat::UserProperty + 52;
}

namespace ImageMeta {
constexpr int Original = QTextFormat::UserProperty + 60;
constexpr int Rotation = QTextFormat::UserProperty + 61;
constexpr int WantedWidth = QTextFormat::UserProperty + 62;
constexpr int WantedHeight = QTextFormat::UserProperty + 63;
}

namespace FontMeta {
constexpr int AutoFamily = QTextFormat::UserProperty + 70;
constexpr int Queue = QTextFormat::UserProperty + 71;
constexpr int English = QTextFormat::UserProperty + 72;
}

namespace FormulaMeta {
constexpr int Source = QTextFormat::UserProperty + 100;
constexpr int Display = QTextFormat::UserProperty + 101;
constexpr int FontSize = QTextFormat::UserProperty + 102;
constexpr int WidthAt10 = QTextFormat::UserProperty + 103;
constexpr int HeightAt10 = QTextFormat::UserProperty + 104;
constexpr int DescentFraction = QTextFormat::UserProperty + 105;
constexpr int InlinePadTop = QTextFormat::UserProperty + 106;
constexpr int InlinePadBottom = QTextFormat::UserProperty + 107;
}

namespace BlockMeta {
constexpr int ChineseIndent = QTextFormat::UserProperty + 92;
}

namespace LayoutMeta {
constexpr int BaseLeft = QTextFormat::UserProperty + 93;
constexpr int BaseRight = QTextFormat::UserProperty + 94;
}

namespace TableMeta {
constexpr int BaseWidths = QTextFormat::UserProperty + 90;
constexpr int PercentInfo = QTextFormat::UserProperty + 95;
constexpr int BasePadding = QTextFormat::UserProperty + 96;
}

namespace ZoomMeta {
constexpr int PointSize = QTextFormat::UserProperty + 80;
constexpr int ImageWidth = QTextFormat::UserProperty + 81;
constexpr int ImageHeight = QTextFormat::UserProperty + 82;
inline double factor(const QTextDocument *doc) {
  if (!doc)
    return 1.0;
  const double value = doc->property("guidanceZoomFactor").toDouble();
  return value > 0.01 ? value : 1.0;
}
inline double basePointSize(const QTextCharFormat &f) {
  if (f.hasProperty(PointSize)) {
    const double base = f.property(PointSize).toDouble();
    if (base > 0)
      return base;
  }
  return f.fontPointSize();
}
inline void setDisplayPointSize(QTextCharFormat &f, double points,
                                double factor) {
  if (points <= 0) {
    f.clearProperty(QTextFormat::FontPointSize);
    f.clearProperty(PointSize);
    return;
  }
  f.setFontPointSize(points);
  if (factor > 0 && qAbs(factor - 1.0) > 1e-6)
    f.setProperty(PointSize, points / factor);
  else
    f.clearProperty(PointSize);
}
inline double baseImageWidth(const QTextCharFormat &f) {
  if (f.hasProperty(ImageWidth))
    return f.property(ImageWidth).toDouble();
  return f.toImageFormat().width();
}
inline double baseImageHeight(const QTextCharFormat &f) {
  if (f.hasProperty(ImageHeight))
    return f.property(ImageHeight).toDouble();
  return f.toImageFormat().height();
}
inline void setDisplayImageSize(QTextCharFormat &f, double width, double height,
                                double factor) {
  auto img = f.toImageFormat();
  img.setWidth(width);
  img.setHeight(height);
  if (factor > 0 && qAbs(factor - 1.0) > 1e-6) {
    if (width > 0)
      img.setProperty(ImageWidth, width / factor);
    else
      img.clearProperty(ImageWidth);
    if (height > 0)
      img.setProperty(ImageHeight, height / factor);
    else
      img.clearProperty(ImageHeight);
  } else {
    img.clearProperty(ImageWidth);
    img.clearProperty(ImageHeight);
  }
  f = img;
}
}

namespace FormulaMeta {
inline bool isFormula(const QTextCharFormat &f) {
  return f.isImageFormat() && f.hasProperty(Source);
}
inline double totalHeightAt10(const QTextCharFormat &f, double h10) {
  return h10 + qMax(0.0, f.property(InlinePadTop).toDouble()) +
         qMax(0.0, f.property(InlinePadBottom).toDouble());
}
inline QSizeF expectedDisplaySize(double w10, double h10, double baseFont,
                                  double zoomFactor) {
  const double zoom = zoomFactor > 0.01 ? zoomFactor : 1.0;
  return QSizeF(w10 * baseFont / 10.0 * zoom,
                h10 * baseFont / 10.0 * zoom);
}
inline void applyGeometry(QTextCharFormat &f, double zoomFactor) {
  if (!isFormula(f))
    return;
  const double w10 = f.property(WidthAt10).toDouble();
  const double h10 = f.property(HeightAt10).toDouble();
  double font = f.property(FontSize).toDouble();
  if (font <= 0.01)
    font = 11.0;
  if (w10 <= 0 || h10 <= 0)
    return;
  const double zoom = zoomFactor > 0.01 ? zoomFactor : 1.0;
  const double totalH = totalHeightAt10(f, h10);
  const QSizeF size(w10 * font / 10.0 * zoom,
                    totalH * font / 10.0 * zoom);
  ZoomMeta::setDisplayImageSize(f, size.width(), size.height(), zoom);
}
inline void setBaseFontSize(QTextCharFormat &f, double newBaseFont,
                            double zoomFactor) {
  if (!isFormula(f) || newBaseFont <= 0.01)
    return;
  double w10 = f.property(WidthAt10).toDouble();
  double h10 = f.property(HeightAt10).toDouble();
  if (w10 <= 0 || h10 <= 0) {
    const double oldFont = f.property(FontSize).toDouble();
    if (oldFont > 0.01) {
      w10 = ZoomMeta::baseImageWidth(f) / oldFont * 10.0;
      h10 = ZoomMeta::baseImageHeight(f) / oldFont * 10.0;
      f.setProperty(WidthAt10, w10);
      f.setProperty(HeightAt10, h10);
    }
  }
  f.setProperty(FontSize, newBaseFont);
  f.clearProperty(ImageMeta::WantedWidth);
  f.clearProperty(ImageMeta::WantedHeight);
  applyGeometry(f, zoomFactor);
}
inline double displayFontSize(const QTextCharFormat &f, double zoomFactor) {
  const double base = f.property(FontSize).toDouble();
  const double zoom = zoomFactor > 0.01 ? zoomFactor : 1.0;
  return base > 0 ? base * zoom : 0.0;
}
inline double effectiveFontSize(const QTextCharFormat &f, double zoomFactor,
                                double *scaleOut = nullptr) {
  if (scaleOut)
    *scaleOut = 1.0;
  if (!isFormula(f))
    return f.property(FontSize).toDouble();
  double font = f.property(FontSize).toDouble();
  if (font <= 0.01)
    font = 11.0;
  const double w10 = f.property(WidthAt10).toDouble();
  const double h10 = f.property(HeightAt10).toDouble();
  if (w10 <= 0 || h10 <= 0)
    return font;
  const double zoom = zoomFactor > 0.01 ? zoomFactor : 1.0;
  const auto img = f.toImageFormat();
  const double totalH10 = totalHeightAt10(f, h10);
  const QSizeF expected(w10 * font / 10.0 * zoom,
                        totalH10 * font / 10.0 * zoom);
  double w = img.width();
  double h = img.height();
  if (img.hasProperty(ImageMeta::WantedWidth) &&
      img.hasProperty(ImageMeta::WantedHeight)) {
    const double ww = img.property(ImageMeta::WantedWidth).toDouble();
    const double wh = img.property(ImageMeta::WantedHeight).toDouble();
    if (ww > 0.01 && wh > 0.01) {
      w = ww * zoom;
      h = wh * zoom;
    }
  }
  if (qAbs(w - expected.width()) <= 0.05 &&
      qAbs(h - expected.height()) <= 0.05)
    return font;
  const double naturalW = w10 * font / 10.0 * zoom;
  const double naturalH = totalH10 * font / 10.0 * zoom;
  if (naturalW <= 0.01 || naturalH <= 0.01 || w <= 0.01 || h <= 0.01)
    return font;
  const double sx = w / naturalW;
  const double sy = h / naturalH;
  if (sx <= 0.01 || sy <= 0.01)
    return font;
  const double scale = std::sqrt(sx * sy);
  if (scaleOut)
    *scaleOut = scale;
  return font * scale;
}
}

namespace Markdown {
inline QTextBlockFormat standardParagraphFormat(const QTextDocument *doc) {
  QTextBlockFormat format;
  format.setTopMargin(0);
  format.setLineHeight(100, QTextBlockFormat::ProportionalHeight);
  const double height =
      doc ? QFontMetricsF(doc->defaultFont()).height() : 15.0;
  format.setBottomMargin(qMax(3, qRound(height * 0.45)));
  return format;
}
inline bool code(const QTextBlock &b) {
  return b.isValid() &&
         (b.blockFormat().hasProperty(QTextFormat::BlockCodeLanguage) ||
          b.blockFormat().hasProperty(QTextFormat::BlockCodeFence));
}
inline bool special(const QTextCharFormat &f) {
  return f.isImageFormat() || f.fontFixedPitch() || f.isAnchor() ||
         f.objectType() != QTextFormat::NoObject;
}
inline QList<QTextTable *> tables(QTextDocument *doc) {
  QList<QTextTable *> result;
  for (auto *frame : doc->rootFrame()->childFrames())
    if (auto *table = qobject_cast<QTextTable *>(frame))
      result << table;
  return result;
}
inline void normalizeTable(QTextTable *table) {
  if (!table)
    return;
  const auto old = table->format();
  QTextTableFormat f;
  f.setHeaderRowCount(1);
  f.setBorderCollapse(false);
  f.setBorder(1);
  f.setBorderStyle(QTextFrameFormat::BorderStyle_Solid);
  f.setBorderBrush(QApplication::palette().mid());
  f.setCellPadding(old.cellPadding());
  f.setCellSpacing(0);
  f.setWidth(old.width());
  if (!old.columnWidthConstraints().isEmpty())
    f.setColumnWidthConstraints(old.columnWidthConstraints());
  f.setAlignment(Qt::AlignLeft);
  if (table->format() != f)
    table->setFormat(f);
  for (int r = 0; r < table->rows(); ++r)
    for (int col = 0; col < table->columns(); ++col) {
      auto cell = table->cellAt(r, col);
      QTextTableCellFormat fmt = cell.format().toTableCellFormat();
      if (!fmt.isValid())
        fmt = QTextTableCellFormat();
      fmt.setBorderStyle(QTextFrameFormat::BorderStyle_Solid);
      fmt.setBorderBrush(QApplication::palette().mid());
      fmt.setBorder(0);
      fmt.setRightBorder(1);
      fmt.setBottomBorder(1);
      if (cell.format() != fmt)
        cell.setFormat(fmt);
    }
}
inline void layoutTable(QTextTable *table, const QList<int> &widths,
                        int padding) {
  const auto oldFormat = table->format();
  QTextTableFormat f;
  f.setAlignment(Qt::AlignLeft);
  f.setHeaderRowCount(1);
  f.setBorderCollapse(false);
  f.setBorder(1);
  f.setBorderStyle(QTextFrameFormat::BorderStyle_Solid);
  f.setBorderBrush(QApplication::palette().mid());
  f.setCellPadding(padding);
  f.setCellSpacing(0);
  QList<QTextLength> sizes;
  int total = 0;
  for (int i = 0; i < table->columns(); ++i) {
    int w = widths.value(i);
    if (w > 0)
      total += w;
    sizes << (w > 0 ? QTextLength(QTextLength::FixedLength, w)
                    : QTextLength(QTextLength::PercentageLength,
                                  100.0 / table->columns()));
  }
  f.setWidth(total ? QTextLength(QTextLength::FixedLength, total)
                   : QTextLength(QTextLength::PercentageLength, 100));
  f.setColumnWidthConstraints(sizes);
  if (table->format() != f)
    table->setFormat(f);
  normalizeTable(table);
}
inline QList<int> widths(QTextTable *table) {
  QList<int> result;
  for (auto w : table->format().columnWidthConstraints())
    result << (w.type() == QTextLength::FixedLength ? qRound(w.rawValue()) : 0);
  return result;
}
inline void read(QTextDocument *doc, QString source) {
  // Table layout is an optional comment; the table itself stays ordinary GFM.
  static const QRegularExpression layout(
      R"(\n*<!--guidance-tables:(\[[^\n]*\])-->\s*$)");
  auto match = layout.match(source);
  QJsonArray sizes;
  if (match.hasMatch()) {
    sizes = QJsonDocument::fromJson(match.captured(1).toUtf8()).array();
    source.truncate(match.capturedStart());
  }
  // Qt skips empty fences entirely. Preserve their insertion point.
  static const QRegularExpression emptyFence(
      "(?m)^(```[^\\n`]*)\\n(?:\\n)?```[ \\t]*$");
  source.replace(emptyFence, "\\1\n\u200b\n```");
  doc->setMarkdown(source);
  int n = 0;
  for (auto *table : tables(doc)) {
    auto values = sizes.at(n++).toArray();
    QList<int> w;
    for (int i = 1; i < values.size(); ++i)
      w << qBound(0, values.at(i).toInt(), 4000);
    layoutTable(table, w, qBound(0, values.at(0).toInt(5), 60));
  }
  static const QRegularExpression dimensions(R"(\|(\d{1,5})(?:x(\d{1,5}))?$)");
  for (auto b = doc->begin(); b.isValid(); b = b.next()) {
    if (code(b) && b.text() == "\u200b") {
      QTextCursor empty(b);
      empty.deleteChar();
    }
    auto text = b.text();
    for (int i = 0; i < text.size(); ++i) {
      if (text.at(i) != QChar::ObjectReplacementCharacter)
        continue;
      QTextCursor c(b);
      c.setPosition(b.position() + i);
      c.movePosition(QTextCursor::NextCharacter, QTextCursor::KeepAnchor);
      auto f = c.charFormat().toImageFormat();
      if (!f.isValid())
        continue;
      QString alt = f.stringProperty(QTextFormat::ImageAltText);
      auto m = dimensions.match(alt);
      if (!m.hasMatch())
        continue;
      f.setWidth(qBound(1, m.captured(1).toInt(), 8192));
      if (!m.captured(2).isEmpty())
        f.setHeight(qBound(1, m.captured(2).toInt(), 8192));
      f.setProperty(QTextFormat::ImageAltText, alt.left(m.capturedStart()));
      c.setCharFormat(f);
    }
  }
}

inline QString span(const QTextFragment &frag, bool inHeading = false,
                    const QFont *defaultFont = nullptr) {
  auto f = frag.charFormat();
  if (special(f))
    return {};
  QStringList css;
  if (f.hasProperty(QTextFormat::FontFamilies) &&
      !f.property(FontMeta::AutoFamily).toBool()) {
    const QStringList families = f.fontFamilies().toStringList();
    const QStringList docFamilies =
        defaultFont ? defaultFont->families() : QStringList();
    const QStringList queue =
        qApp ? qApp->property("guidanceFontQueue").toStringList()
             : QStringList();
    const QString english =
        qApp ? qApp->property("guidanceEnglishFont").toString() : QString();
    const bool isDefault =
        families == docFamilies ||
        (!queue.isEmpty() && families == queue) ||
        (!english.isEmpty() && families == QStringList{english});
    if (!isDefault) {
      const QString family = families.value(0);
      if (!family.isEmpty())
        css << "font-family:" + family.toHtmlEscaped();
    }
  }
  const double basePoints = ZoomMeta::basePointSize(f);
  if (basePoints > 0 && !inHeading) {
    const double displayedPoints =
        f.fontPointSize() > 0 ? f.fontPointSize() : basePoints;
    const double docPoints = defaultFont ? defaultFont->pointSizeF() : 0.0;
    if (docPoints <= 0.1 || qAbs(displayedPoints - docPoints) > 0.05)
      css << "font-size:" + QString::number(basePoints) + "pt";
  }
  if (f.fontUnderline())
    css << "text-decoration:underline";
  if (f.hasProperty(QTextFormat::BackgroundBrush))
    css << "background-color:" + f.background().color().name();
  if (f.hasProperty(QTextFormat::ForegroundBrush))
    css << "color:" + f.foreground().color().name();
  if (f.verticalAlignment() == QTextCharFormat::AlignSuperScript)
    css << "vertical-align:super";
  if (f.verticalAlignment() == QTextCharFormat::AlignSubScript)
    css << "vertical-align:sub";
  if (css.isEmpty())
    return {};
  if (!inHeading && f.fontWeight() >= QFont::Bold)
    css << "font-weight:700";
  if (!inHeading && f.fontItalic())
    css << "font-style:italic";
  if (!inHeading && f.fontStrikeOut())
    css << "text-decoration:line-through";
  auto text = frag.text().toHtmlEscaped();
  text.replace('|', "&#124;")
      .replace('*', "&#42;")
      .replace('_', "&#95;")
      .replace('`', "&#96;");
  return "<span style=\"" + css.join(';') + "\">" + text + "</span>";
}

// Let Qt write the Markdown structure. Replace only runs its writer cannot
// express.
inline QString write(QTextDocument *doc, bool pure = false) {
  std::unique_ptr<QTextDocument> pureDoc;
  if (pure) {
    pureDoc.reset(doc->clone());
    struct FormatChange {
      int from, to;
      QTextCharFormat format;
    };
    QList<FormatChange> changes;
    for (auto b = pureDoc->begin(); b.isValid(); b = b.next()) {
      for (auto it = b.begin(); !it.atEnd(); ++it) {
        const auto frag = it.fragment();
        auto f = frag.charFormat();
        if (f.isImageFormat())
          continue;
        QTextCharFormat nf = f;
        nf.clearProperty(QTextFormat::FontFamilies);
        nf.clearProperty(QTextFormat::FontPointSize);
        nf.clearProperty(QTextFormat::FontUnderline);
        nf.clearProperty(QTextFormat::TextUnderlineStyle);
        nf.clearProperty(QTextFormat::FontOverline);
        nf.clearProperty(QTextFormat::FontCapitalization);
        nf.clearProperty(QTextFormat::FontLetterSpacing);
        nf.clearProperty(QTextFormat::FontLetterSpacingType);
        nf.clearProperty(QTextFormat::FontWordSpacing);
        nf.clearProperty(QTextFormat::TextOutline);
        nf.clearProperty(QTextFormat::ForegroundBrush);
        nf.clearProperty(QTextFormat::BackgroundBrush);
        nf.clearProperty(QTextFormat::TextUnderlineColor);
        nf.clearProperty(QTextFormat::TextVerticalAlignment);
        nf.clearProperty(InlineMeta::FamilySet);
        nf.clearProperty(InlineMeta::Family);
        nf.clearProperty(InlineMeta::PointSize);
        nf.clearProperty(FontMeta::AutoFamily);
        nf.clearProperty(FontMeta::Queue);
        nf.clearProperty(FontMeta::English);
        nf.clearProperty(ZoomMeta::PointSize);
        nf.clearProperty(MonoMeta::Cjk);
        nf.clearProperty(MonoMeta::BasePointSize);
        if (nf != f)
          changes.append({frag.position(), frag.position() + frag.length(), nf});
      }
    }
    if (!changes.isEmpty()) {
      QTextCursor edit(pureDoc.get());
      edit.beginEditBlock();
      for (const auto &change : changes) {
        edit.setPosition(change.from);
        edit.setPosition(change.to, QTextCursor::KeepAnchor);
        edit.setCharFormat(change.format);
      }
      edit.endEditBlock();
    }
  }
  QTextDocument *sourceDoc = pure ? pureDoc.get() : doc;
  const QFont defaultFont = doc->defaultFont();
  struct Replacement {
    int pos, length;
    QString text;
  };
  QList<Replacement> replacements;
  for (auto b = sourceDoc->begin(); b.isValid(); b = b.next()) {
    if (code(b)) {
      if (b.text().isEmpty())
        replacements << Replacement{b.position(), 0, QString()};
      continue;
    }
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      auto frag = it.fragment();
      auto f = frag.charFormat();
      QString value;
      if (f.isImageFormat() && f.hasProperty(FormulaMeta::Source)) {
        const QString source = f.property(FormulaMeta::Source).toString();
        value = f.property(FormulaMeta::Display).toBool()
                    ? QString("$$\n%1\n$$").arg(source)
                    : QString("$%1$").arg(source);
      } else if (f.isImageFormat()) {
        auto img = f.toImageFormat();
        QString alt = img.stringProperty(QTextFormat::ImageAltText);
        alt.replace(']', "&#93;").replace('|', "&#124;");
        if (!pure) {
          const double width = ZoomMeta::baseImageWidth(f);
          const double height = ZoomMeta::baseImageHeight(f);
          if (width > 0) {
            alt += "|" + QString::number(qRound(width));
            if (height > 0)
              alt += "x" + QString::number(qRound(height));
          }
        }
        value = "![" + alt + "](" + img.name() + ")";
      } else if (!pure)
        value = span(frag, b.blockFormat().headingLevel() > 0,
                     &defaultFont);
      if (!value.isEmpty())
        replacements << Replacement{frag.position(), frag.length(), value};
    }
  }
  QJsonArray formulaSizes;
  for (auto b = sourceDoc->begin(); b.isValid(); b = b.next()) {
    if (code(b))
      continue;
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      const auto cf = it.fragment().charFormat();
      if (!FormulaMeta::isFormula(cf))
        continue;
      double font = FormulaMeta::effectiveFontSize(
          cf, ZoomMeta::factor(sourceDoc));
      if (font <= 0.1)
        font = cf.property(FormulaMeta::FontSize).toDouble();
      formulaSizes.append(font);
    }
  }
  QJsonArray sizes;
  for (auto *table : tables(sourceDoc)) {
    QJsonArray row{qRound(table->format().cellPadding())};
    for (int w : widths(table))
      row.append(w);
    sizes.append(row);
  }
  QString result;
  if (replacements.isEmpty())
    result = sourceDoc->toMarkdown();
  else {
    std::unique_ptr<QTextDocument> copy(sourceDoc->clone());
    QTextCursor c(copy.get());
    QString prefix = QChar(0xe000);
    const auto raw = sourceDoc->toRawText();
    while (raw.contains(prefix))
      prefix += QChar(0xe001);
    auto token = [&](int i) {
      return prefix + QString::number(i) + QChar(0xe002);
    };
    for (int i = replacements.size() - 1; i >= 0; --i) {
      auto &r = replacements[i];
      c.setPosition(r.pos);
      c.setPosition(r.pos + r.length, QTextCursor::KeepAnchor);
      c.insertText(token(i), QTextCharFormat());
    }
    result = copy->toMarkdown();
    for (int i = 0; i < replacements.size(); ++i)
      result.replace(token(i), replacements[i].text);
  }
  if (!sizes.isEmpty()) {
    // Qt emits a zero-width separator for blank header cells.
    auto lines = result.split('\n');
    bool fenced = false;
    for (int i = 1; i < lines.size(); ++i) {
      if (lines[i - 1].startsWith("```"))
        fenced = !fenced;
      if (fenced || !lines[i - 1].startsWith('|') || !lines[i].startsWith('|'))
        continue;
      static const QRegularExpression separator(R"(^\|[-:|]+\|$)");
      if (!separator.match(lines[i]).hasMatch())
        continue;
      auto cells = lines[i].split('|');
      for (int j = 1; j < cells.size() - 1; ++j)
        if (cells[j].isEmpty())
          cells[j] = "---";
      lines[i] = cells.join('|');
      while (i + 1 < lines.size() && lines[i + 1].startsWith('|'))
        ++i;
    }
    result = lines.join('\n');
    if (!pure)
      result += "\n<!--guidance-tables:" +
                QJsonDocument(sizes).toJson(QJsonDocument::Compact) + "-->\n";
  }
  if (!pure && !formulaSizes.isEmpty())
    result += "\n<!--guidance-formulas:" +
              QJsonDocument(formulaSizes).toJson(QJsonDocument::Compact) +
              "-->\n";
  return result;
}
} // namespace Markdown
