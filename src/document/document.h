#pragma once
#include "document/markdown.h"
#include <QCryptographicHash>
#include <climits>
#include <memory>

// HTML carries the rich formatting. A trailing comment preserves Qt properties
// which have no reliable HTML round trip (notably code fences and task
// markers).
namespace RichDocument {
// A Qt format boundary can split or join any number of identical
// objects. The logical occurrence count must not depend on that split.
inline QString blockTextHash(const QTextBlock &block,bool legacy=false) {
  QCryptographicHash digest(QCryptographicHash::Sha1);
  digest.addData(block.text().toUtf8());
  digest.addData(QByteArrayView("\n--images--"));
  for (auto it = block.begin(); !it.atEnd(); ++it) {
    const auto frag=it.fragment();
    const auto cf=frag.charFormat();
    if (!cf.isImageFormat()) continue;
    const auto name=cf.toImageFormat().name().toUtf8();
    const int count=legacy ? 1 : frag.length();
    for (int i=0;i<count;++i) {
      digest.addData(QByteArrayView("\x1f"));
      digest.addData(name);
    }
  }
  return QString::fromLatin1(digest.result().toHex());
}
inline QString write(QTextDocument *doc) {
  if (doc->isEmpty() && Markdown::bodyLine(doc->begin()))
    return {};
  QJsonArray blocks;
  const double exportSize = doc->defaultFont().pointSizeF();
  for (auto b = doc->begin(); b.isValid(); b = b.next()) {
    auto f = LayoutMeta::logicalAlignment(b.blockFormat());
    QJsonObject meta;
    // Qt omits align="left" on export. An explicit left alignment must
    // survive even when another reader defaults to justified paragraphs.
    if (f.hasProperty(QTextFormat::BlockAlignment) && f.alignment().testFlag(Qt::AlignLeft) && Markdown::proseBlock(b))
      meta["leftAligned"] = true;
    if (f.hasProperty(LayoutMeta::LineSpacing))
      meta["lineSpacing"] = f.doubleProperty(LayoutMeta::LineSpacing);
    if (f.hasProperty(LayoutMeta::ParagraphDefault)) {
      meta["paragraphDefault"] = f.boolProperty(LayoutMeta::ParagraphDefault);
      if (f.hasProperty(LayoutMeta::ParagraphFields))
        meta["paragraphFields"] = LayoutMeta::paragraphFields(f);
      f = Markdown::withoutParagraphDefault(f, doc);
    } else if (Markdown::bodyLine(b)) {
      meta["paragraphDefault"] = true;
    }
    if (f.boolProperty(BlockMeta::HardBreak) ||
        (f.boolProperty(BlockMeta::EmptyParagraph) && b.length() == 1)) {
      meta["hardBreak"] = true;
      if ((LayoutMeta::paragraphFields(f) & LayoutMeta::After) && !f.bottomMargin())
        meta["noGap"] = true;
    }
    if (f.hasProperty(BlockMeta::LegacyStyle))
      meta["legacyStyle"] = f.stringProperty(BlockMeta::LegacyStyle);
    if (f.boolProperty(BlockMeta::LegacyEmpty))
      meta["legacyEmpty"] = true;
    if (f.boolProperty(BlockMeta::CollapsedEmpty))
      meta["collapsedEmpty"] = true;
    if (Markdown::sourceLine(b)) {
      // A literal Markdown row borrows the code grid, never a code
      // delimiter or an inline-code run. Retain this in the view cache.
      meta["sourceLine"] = true;
      if (Markdown::literalTableRow(b)) meta["literalTableRow"] = true;
    } else if (Markdown::code(b)) {
      meta["fence"] = f.stringProperty(QTextFormat::BlockCodeFence);
      if (!Markdown::sameCodeBlock(b.previous(), b)) meta["fenceStart"] = true;
      meta["code"] = f.stringProperty(QTextFormat::BlockCodeLanguage);
      if (f.indent())
        meta["codeIndent"] = f.indent();
      const auto family = b.charFormat().stringProperty(MonoMeta::Family);
      if (!family.isEmpty())
        meta["codeFamily"] = family;
    }
    if (f.marker() != QTextBlockFormat::MarkerType::NoMarker)
      meta["task"] = int(f.marker());
    if (b.textList()) {
      auto marker = b.charFormat();
      FontMeta::restoreFamilies(marker);
      const auto families = marker.fontFamilies().toStringList();
      if (!marker.boolProperty(FontMeta::AutoFamily) && !families.isEmpty())
        meta["markerFonts"] = QJsonArray::fromStringList(families);
    }
    if (f.intProperty(QTextFormat::BlockQuoteLevel))
      meta["quote"] = f.intProperty(QTextFormat::BlockQuoteLevel);
    if (f.headingLevel())
      meta["heading"] = f.headingLevel();
    if (f.hasProperty(BlockMeta::Anchors))
      meta["anchors"] = QJsonArray::fromStringList(f.property(BlockMeta::Anchors).toStringList());
    if (f.intProperty(BlockMeta::ChineseIndent))
      meta["zhIndent"] = f.intProperty(BlockMeta::ChineseIndent);
    QJsonArray inlineCode, escaped, css, matchingSizes, linkTitles, ruby;
    QVariant previousRuby;
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      auto frag = it.fragment();
      // Qt factors sizes equal to its export font into <body>. That
      // wrapper is discarded so inherited text can adopt the reader's font.
      const auto format = frag.charFormat();
      if (format.hasProperty(Ruby::Reading)) {
        const auto group = format.property(Ruby::Group);
        if (group == previousRuby && !ruby.isEmpty()) {
          auto run = ruby.takeAt(ruby.size() - 1).toArray();
          run[1] = run.at(1).toInt() + frag.length();
          ruby.append(run);
        } else {
          ruby.append(QJsonArray{frag.position() - b.position(), frag.length(),
                                 format.stringProperty(Ruby::Reading), format.stringProperty(Ruby::Style)});
        }
        previousRuby = group;
      } else {
        previousRuby.clear();
      }
      // Qt writes the href to HTML but omits the Markdown link title.
      if (format.isAnchor() && !format.anchorHref().isEmpty() && !format.toolTip().isEmpty())
        linkTitles.append(QJsonArray{frag.position() - b.position(), frag.length(), format.toolTip()});
      const double points = ZoomMeta::basePointSize(format);
      if (!format.isImageFormat() && !format.boolProperty(FontMeta::AutoSize) && points > 0 &&
          qFuzzyCompare(points, exportSize))
        matchingSizes.append(QJsonArray{frag.position() - b.position(), frag.length(), points});
      // Qt's HTML exporter drops letter spacing and CSS it cannot render.
      if (!Markdown::code(b) && Markdown::supportsScriptFont(format) &&
          (format.hasProperty(InlineMeta::ExtraCss) || format.hasProperty(QTextFormat::FontLetterSpacing))) {
        QJsonArray run{frag.position() - b.position(), frag.length(), format.stringProperty(InlineMeta::ExtraCss)};
        if (format.hasProperty(QTextFormat::FontLetterSpacing)) {
          run.append(format.fontLetterSpacing());
          run.append(int(format.fontLetterSpacingType()));
        }
        css.append(run);
      }
      if (frag.charFormat().boolProperty(InlineMeta::Escaped))
        escaped.append(QJsonArray{frag.position() - b.position(), frag.length()});
      if (!Markdown::verbatim(b) && frag.charFormat().fontFixedPitch()) {
        const auto cf = frag.charFormat();
        QJsonArray run{frag.position() - b.position(), frag.length()};
        if (cf.hasProperty(InlineMeta::FamilySet)) {
          run.append(cf.property(InlineMeta::FamilySet).toBool());
          run.append(cf.property(InlineMeta::Family).toString());
          run.append(cf.property(InlineMeta::PointSize).toDouble());
        }
        const auto family = cf.stringProperty(MonoMeta::Family);
        if (!family.isEmpty()) {
          while (run.size() < 5)
            run.append(QJsonValue::Null);
          run.append(family);
        }
        inlineCode.append(run);
      }
    }
    if (!ruby.isEmpty())
      meta["ruby"] = ruby;
    if (!linkTitles.isEmpty())
      meta["linkTitles"] = linkTitles;
    if (!inlineCode.isEmpty())
      meta["inline"] = inlineCode;
    if (!matchingSizes.isEmpty())
      meta["sizes"] = matchingSizes;
    if (!escaped.isEmpty())
      meta["escaped"] = escaped;
    if (!css.isEmpty())
      meta["css"] = css;
    QJsonArray images;
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      auto frag = it.fragment();
      auto cf = frag.charFormat();
      if (!cf.isImageFormat() || FormulaMeta::isFormula(cf))
        continue;
      if (cf.hasProperty(ImageMeta::Original) ||
          cf.hasProperty(ImageMeta::Rotation) ||
          cf.hasProperty(ImageMeta::WantedWidth) || cf.hasProperty(ImageMeta::ExplicitSize)) {
        QJsonArray imageRun{frag.position() - b.position(),
                            cf.property(ImageMeta::Original).toString(),
                            cf.property(ImageMeta::Rotation).toDouble()};
        if (cf.hasProperty(ImageMeta::WantedWidth) || cf.hasProperty(ImageMeta::ExplicitSize)) {
          imageRun.append(cf.property(ImageMeta::WantedWidth).toDouble());
          imageRun.append(cf.property(ImageMeta::WantedHeight).toDouble());
          imageRun.append(cf.intProperty(ImageMeta::ExplicitSize));
        }
        for (int n = 0; n < frag.length(); ++n) {
          imageRun[0] = frag.position() - b.position() + n;
          images.append(imageRun);
        }
      }
    }
    if (!images.isEmpty())
      meta["images"] = images;
    QJsonArray formulas;
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      auto frag = it.fragment();
      auto cf = frag.charFormat();
      if (!FormulaMeta::isFormula(cf))
        continue;
      const double font = Markdown::authoredPointSize(cf);
      QJsonArray run{frag.position() - b.position(),
                     cf.property(FormulaMeta::Source).toString(),
                     cf.property(FormulaMeta::Display).toBool(),
                     font,
                     cf.property(FormulaMeta::WidthAt10).toDouble(),
                     cf.property(FormulaMeta::HeightAt10).toDouble()};
      FormulaMeta::appendColors(run, cf);
      for (int n = 0; n < frag.length(); ++n) {
        run[0] = frag.position() - b.position() + n;
        formulas.append(run);
      }
    }
    if (!formulas.isEmpty())
      meta["formulas"] = formulas;
    QJsonArray fontQueues, webColors;
    int colorStart = -1, colorEnd = -1;
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      auto frag = it.fragment();
      auto cf = frag.charFormat();
      if (WebMeta::localColors(cf)) {
        const int from = frag.position() - b.position();
        if (from != colorEnd) {
          if (colorStart >= 0)
            webColors.append(QJsonArray{colorStart, colorEnd});
          colorStart = from;
        }
        colorEnd = from + frag.length();
      }
      if (!cf.hasProperty(FontMeta::Queue) && !cf.hasProperty(FontMeta::English))
        continue;
      QJsonArray run{frag.position() - b.position(), frag.length()};
      // Preserve absence separately from an explicit empty override.
      run.append(cf.hasProperty(FontMeta::Queue) ?
          QJsonValue(QJsonArray::fromStringList(cf.property(FontMeta::Queue).toStringList())) : QJsonValue::Null);
      run.append(cf.hasProperty(FontMeta::English) ?
          QJsonValue(cf.stringProperty(FontMeta::English)) : QJsonValue::Null);
      fontQueues.append(run);
    }
    if (!fontQueues.isEmpty())
      meta["fontQueues"] = fontQueues;
    if (colorStart >= 0) {
      webColors.append(QJsonArray{colorStart, colorEnd});
      meta["webColors"] = webColors;
    }
    if (!meta.isEmpty()) {
      meta["block"] = b.blockNumber();
      meta["text"] = blockTextHash(b);
      blocks.append(meta);
    }
  }
  struct FontCleanup {
    int from, to;
    QTextCharFormat format;
  };
  QList<FontCleanup> cleanups;
  for (auto b = doc->begin(); b.isValid(); b = b.next()) {
    for (auto it = b.begin(); !it.atEnd(); ++it) {
      auto frag = it.fragment();
      auto cf = frag.charFormat();
      bool changed = false;
      if (cf.hasProperty(FontMeta::MissingFamilies)) {
        FontMeta::restoreFamilies(cf);
        changed = true;
      }
      if (cf.property(FontMeta::AutoFamily).toBool()) {
        cf.clearProperty(QTextFormat::FontFamilies);
        cf.clearProperty(FontMeta::AutoFamily);
        changed = true;
      }
      if (cf.hasProperty(ZoomMeta::PointSize)) {
        const double base = cf.property(ZoomMeta::PointSize).toDouble();
        if (base > 0)
          cf.setFontPointSize(base);
        else
          cf.clearProperty(QTextFormat::FontPointSize);
        cf.clearProperty(ZoomMeta::PointSize);
        changed = true;
      }
      if (cf.isImageFormat()) {
        bool imageChanged = false;
        auto img = cf.toImageFormat();
        if (FormulaMeta::isFormula(cf)) {
          const double fs = cf.property(FormulaMeta::FontSize).toDouble();
          const double w10 = cf.property(FormulaMeta::WidthAt10).toDouble();
          const double h10 = cf.property(FormulaMeta::HeightAt10).toDouble();
          if (fs > 0.01 && w10 > 0 && h10 > 0) {
            img.setWidth(w10 * fs / 10.0);
            img.setHeight(h10 * fs / 10.0);
          }
          img.clearProperty(ZoomMeta::ImageWidth);
          img.clearProperty(ZoomMeta::ImageHeight);
          cf = img;
          changed = true;
        } else if (img.hasProperty(ZoomMeta::ImageWidth)) {
          const double base = img.property(ZoomMeta::ImageWidth).toDouble();
          if (base > 0)
            img.setWidth(base);
          img.clearProperty(ZoomMeta::ImageWidth);
          imageChanged = true;
        }
        if (img.hasProperty(ZoomMeta::ImageHeight)) {
          const double base = img.property(ZoomMeta::ImageHeight).toDouble();
          if (base > 0)
            img.setHeight(base);
          img.clearProperty(ZoomMeta::ImageHeight);
          imageChanged = true;
        }
        if (imageChanged) {
          cf = img;
          changed = true;
        }
      }
      if (cf.hasProperty(MonoMeta::Cjk) ||
          cf.hasProperty(MonoMeta::BasePointSize)) {
        const double base =
            cf.property(MonoMeta::BasePointSize).toDouble();
        cf.clearProperty(MonoMeta::Cjk);
        cf.clearProperty(MonoMeta::BasePointSize);
        cf.clearProperty(QTextFormat::FontLetterSpacing);
        cf.clearProperty(QTextFormat::FontLetterSpacingType);
        cf.clearProperty(QTextFormat::FontStretch);
        cf.clearProperty(ZoomMeta::PointSize);
        cf.clearProperty(QTextFormat::FontFamilies);
        cf.setFontFixedPitch(true);
        if (base > 0.1)
          cf.setFontPointSize(base);
        changed = true;
      }
      if (cf.boolProperty(FontMeta::AutoSize)) {
        ZoomMeta::setDisplayPointSize(cf, 0, 1);
        changed = true;
      }
      if (changed)
        cleanups.append({frag.position(), frag.position() + frag.length(), cf});
    }
  }
  auto htmlDoc = Markdown::snapshotDocument(doc);
  QTextCursor batch(htmlDoc.get());
  batch.beginEditBlock();
  // The top and scroll-past-end margins belong to the viewport. Qt serializes them
  // as a root table, which adds a spurious paragraph to an empty entry.
  auto root = htmlDoc->rootFrame()->frameFormat();
  root.setTopMargin(htmlDoc->documentMargin());
  root.setBottomMargin(htmlDoc->documentMargin());
  htmlDoc->rootFrame()->setFrameFormat(root);
  for (const auto &cleanup : cleanups) {
    QTextCursor fc(htmlDoc.get());
    fc.setPosition(cleanup.from);
    fc.setPosition(cleanup.to, QTextCursor::KeepAnchor);
    fc.setCharFormat(cleanup.format);
  }
  for (auto b = htmlDoc->begin(); b.isValid(); b = b.next()) {
    QTextCursor bc(htmlDoc.get());
    bc.setPosition(b.position());
    auto bcf = bc.blockCharFormat();
    // Qt exports a list marker's font as inherited CSS on the entire <li>.
    // Keep it separate so text reset to the default cannot inherit it again.
    if (b.textList()) {
      bcf.clearProperty(QTextFormat::FontFamilies);
      if (b.length() > 1)
        Markdown::listMarkerStyle(bcf);
    }
    if (bcf.boolProperty(FontMeta::AutoSize))
      ZoomMeta::setDisplayPointSize(bcf, 0, 1);
    if (bcf.hasProperty(ZoomMeta::PointSize)) {
      const double base = bcf.property(ZoomMeta::PointSize).toDouble();
      if (base > 0)
        bcf.setFontPointSize(base);
      else
        bcf.clearProperty(QTextFormat::FontPointSize);
      bcf.clearProperty(ZoomMeta::PointSize);
    }
    if (bcf != bc.blockCharFormat())
      bc.setBlockCharFormat(bcf);
    auto bf = Markdown::withoutParagraphDefault(b.blockFormat(), doc);
    if (bf.hasProperty(LayoutMeta::LineSpacing) && !bf.doubleProperty(LayoutMeta::LineSpacing)) {
      bf.clearProperty(QTextFormat::LineHeight);
      bf.clearProperty(QTextFormat::LineHeightType);
    }
    if (bf.boolProperty(LayoutMeta::ScrollTabs)) {
      bf.clearProperty(LayoutMeta::ScrollTabs);
      bf.clearProperty(QTextFormat::TabPositions);
    }
    if (bf.hasProperty(LayoutMeta::ScrollGap)) {
      bf.setBottomMargin(bf.bottomMargin() - bf.intProperty(LayoutMeta::ScrollGap));
      bf.clearProperty(LayoutMeta::ScrollGap);
    }
    // Qt imports a code paragraph's HTML background as the whole cell's
    // fill. The editor reapplies code shading from the block metadata.
    if (Markdown::verbatim(b)) {
      bf.clearBackground();
    }
    if (bf.hasProperty(LayoutMeta::BaseLeft) ||
        bf.hasProperty(LayoutMeta::BaseRight)) {
      if (bf.hasProperty(LayoutMeta::BaseLeft))
        bf.setLeftMargin(bf.property(LayoutMeta::BaseLeft).toDouble());
      if (bf.hasProperty(LayoutMeta::BaseRight))
        bf.setRightMargin(bf.property(LayoutMeta::BaseRight).toDouble());
      bf.clearProperty(LayoutMeta::BaseLeft);
      bf.clearProperty(LayoutMeta::BaseRight);
    }
    if (bf != b.blockFormat())
      bc.setBlockFormat(bf);
  }
  int tableIndex = 0;
  for (auto *table : Markdown::tables(htmlDoc.get())) {
    auto options = Markdown::tableOptions(table);
    if (!options.isEmpty()) {
      options["tableIndex"] = tableIndex;
      blocks.append(options);
    }
    ++tableIndex;
    auto f = Markdown::authoredTableFormat(table);
    f.setCellPadding(Markdown::basePadding(table));
    f.setLeftMargin(0);
    f.setRightMargin(0);
    f.setTopMargin(0);
    f.setBottomMargin(0);
    // The table options above own explicit alignment, including left.
    f.clearProperty(QTextFormat::BlockAlignment);
    table->setFormat(f);
  }
  batch.endEditBlock();
  QString html = htmlDoc->toHtml();
  html.replace(QRegularExpression("<body\\b[^>]*>"), "<body>");
  // HTML anchors default to underline; Qt writes explicit underlines on the inner span.
  html.replace("<a href=", "<a style=\"text-decoration:none\" href=");
  return html + "\n<!--Guidance:" +
         QJsonDocument(blocks).toJson(QJsonDocument::Compact).toBase64() +
         "-->";
}
inline bool read(QTextDocument *doc, const QString &html) {
  int pos = html.lastIndexOf("\n<!--Guidance:");
  if (pos < 0)
    return false;
  auto blocks =
      QJsonDocument::fromJson(
          QByteArray::fromBase64(html.mid(pos + 14).chopped(3).toLatin1()))
          .array();
  Markdown::readHtml(*doc,html.left(pos));
  const auto tables = Markdown::tables(doc);
  for (auto *table : tables) {
    // Qt can copy the HTML root's implicit left alignment onto each
    // grid. The table options below restore authored alignment.
    auto f = table->format();
    if (f.alignment() == Qt::AlignLeft) {
      f.clearProperty(QTextFormat::BlockAlignment);
      table->setFormat(f);
    }
    Markdown::normalizeTable(table);
  }
  QHash<QString, QList<int>> blocksByHash;
  // Qt's root-frame HTML wrapper gives every unaligned paragraph in it
  // a synthetic AlignLeft. Explicit HTML align="left" includes AlignAbsolute,
  // and Guidance's explicit left choices are reapplied from metadata below.
  for (auto b = doc->begin(); b.isValid(); b = b.next()) {
    if (b.blockFormat().alignment() == Qt::AlignLeft &&
        b.blockFormat().hasProperty(QTextFormat::BlockAlignment) && Markdown::proseBlock(b)) {
      auto f = b.blockFormat();
      f.clearProperty(QTextFormat::BlockAlignment);
      QTextCursor(b).setBlockFormat(f);
    }
    const auto hash=blockTextHash(b);
    blocksByHash[hash].append(b.blockNumber());
    if (b.text().contains(QChar::ObjectReplacementCharacter)) {
      const auto prior=blockTextHash(b,true);
      if (prior!=hash) blocksByHash[prior].append(b.blockNumber());
    }
  }
  QSet<int> usedBlocks;
  for (const auto &entry : blocks) {
    auto meta = entry.toObject();
    if (meta.contains("tableIndex")) {
      if (auto *table = tables.value(meta["tableIndex"].toInt(-1)))
        Markdown::restoreTableOptions(table, meta);
      continue;
    }
    const int originalNumber = meta["block"].toInt(-1);
    if (originalNumber<0) continue;
    const QString wantedHash = meta["text"].toString();
    int blockNumber = originalNumber;
    auto candidate = doc->findBlockByNumber(originalNumber);
    if (!candidate.isValid() || usedBlocks.contains(originalNumber) ||
        (!wantedHash.isEmpty() &&
         blockTextHash(candidate) != wantedHash && blockTextHash(candidate,true) != wantedHash)) {
      const auto matches = blocksByHash.value(wantedHash);
      if (matches.isEmpty())
        continue;
      int best = -1;
      int bestDist = INT_MAX;
      for (int number : matches) {
        if (usedBlocks.contains(number))
          continue;
        const int dist = qAbs(number - originalNumber);
        if (dist < bestDist) {
          best = number;
          bestDist = dist;
        }
      }
      if (best < 0)
        continue;
      blockNumber = best;
    }
    usedBlocks.insert(blockNumber);
    auto b = doc->findBlockByNumber(blockNumber);
    if (!b.isValid())
      continue;
    QTextCursor c(b);
    auto f = b.blockFormat();
    const auto fence = meta["fence"].toString();
    if (meta["sourceLine"].toBool()) {
      f.setProperty(BlockMeta::SourceLine, true);
      if (meta["literalTableRow"].toBool() && c.currentTable())
        f.setProperty(BlockMeta::LiteralTableRow,true);
      f.setProperty(QTextFormat::BlockCodeLanguage, QStringLiteral("markdown"));
    } else if (Markdown::fenceMarker(fence)) {
      // Qt's HTML reader inherits the preceding list's indentation on <pre>.
      // Four leading spaces turn a fenced Markdown block into literal text.
      f.setIndent(meta["codeIndent"].toInt());
      const auto language = meta["code"].toString();
      const auto previous = b.previous();
      if (meta["fenceStart"].toBool() || !Markdown::code(previous)) {
        f.merge(Markdown::openFence(fence, language));
      } else {
        f.setProperty(QTextFormat::BlockCodeLanguage, language);
        f.setProperty(QTextFormat::BlockCodeFence, fence);
        f.setProperty(BlockMeta::FenceOwner, previous.blockFormat().property(BlockMeta::FenceOwner));
      }
      f.setNonBreakableLines(true);
    }
    if (meta.contains("task"))
      f.setMarker(QTextBlockFormat::MarkerType(meta["task"].toInt()));
    if (meta["hardBreak"].toBool())
      f.setProperty(BlockMeta::HardBreak, true);
    if (meta.contains("legacyStyle"))
      f.setProperty(BlockMeta::LegacyStyle,meta["legacyStyle"].toString());
    if (meta["legacyEmpty"].toBool())
      f.setProperty(BlockMeta::LegacyEmpty, true);
    if (meta["collapsedEmpty"].toBool())
      f.setProperty(BlockMeta::CollapsedEmpty, true);
    if (!meta.contains("tableIndex") && b.length() == 1 &&
        !f.boolProperty(BlockMeta::HardBreak) &&
        !f.boolProperty(BlockMeta::LegacyEmpty) &&
        !f.boolProperty(BlockMeta::EmptyParagraph))
      f.setProperty(BlockMeta::CollapsedEmpty, true);
    if (meta.contains("quote"))
      f.setProperty(QTextFormat::BlockQuoteLevel, meta["quote"].toInt());
    if (meta.contains("heading"))
      f.setHeadingLevel(meta["heading"].toInt());
    if (meta.contains("anchors"))
      f.setProperty(BlockMeta::Anchors, meta["anchors"].toVariant().toStringList());
    if (meta.contains("zhIndent"))
      f.setProperty(BlockMeta::ChineseIndent, meta["zhIndent"].toInt());
    if (meta["leftAligned"].toBool())
      f.setAlignment(Qt::AlignLeft);
    if (meta.contains("lineSpacing"))
      LayoutMeta::setLineSpacing(f, meta["lineSpacing"].toDouble());
    if (meta.contains("paragraphDefault")) {
      if (meta["paragraphDefault"].toBool())
        f.setBottomMargin(Markdown::paragraphGap(doc));
      else {
        LayoutMeta::setParagraphFields(f, meta["paragraphFields"].toInt(LayoutMeta::All) & LayoutMeta::All);
        // Qt omits zero margins on HTML import. An explicit paragraph
        // override still owns that zero, even without a single-LF marker.
        if (!f.hasProperty(QTextFormat::BlockBottomMargin))
          f.setBottomMargin(0);
      }
    }
    if (meta["noGap"].toBool()) {
      LayoutMeta::setParagraphFields(f, LayoutMeta::paragraphFields(f) | LayoutMeta::After);
      f.setBottomMargin(0);
    }
    c.setBlockFormat(f);
    if (b.textList() && meta.contains("markerFonts")) {
      QTextCharFormat marker;
      marker.setFontFamilies(meta["markerFonts"].toVariant().toStringList());
      c.mergeBlockCharFormat(marker);
    }
    if (meta.contains("codeFamily") && Markdown::fenceMarker(fence)) {
      QTextCharFormat font;
      font.setProperty(MonoMeta::Family, meta["codeFamily"].toString());
      c.mergeBlockCharFormat(font);
      c.movePosition(QTextCursor::EndOfBlock, QTextCursor::KeepAnchor);
      if (c.hasSelection())
        c.mergeCharFormat(font);
    }
    for (const auto &run : meta.value("linkTitles").toArray()) {
      const auto range = run.toArray();
      const int start = range.at(0).toInt(-1), length = range.at(1).toInt();
      if (start < 0 || length < 1 || start >= b.length() - length || !range.at(2).isString())
        continue;
      c.setPosition(b.position() + start);
      c.setPosition(c.position() + length, QTextCursor::KeepAnchor);
      if (c.charFormat().isAnchor()) {
        QTextCharFormat title;
        title.setToolTip(range.at(2).toString());
        c.mergeCharFormat(title);
      }
    }
    for (const auto &run : meta["css"].toArray()) {
      const auto range = run.toArray();
      const int start = range.at(0).toInt(-1), length = range.at(1).toInt();
      if (start < 0 || length < 1 || start >= b.length() - length)
        continue;
      QTextCharFormat style;
      if (!range.at(2).toString().isEmpty())
        style.setProperty(InlineMeta::ExtraCss, range.at(2).toString());
      if (range.size() >= 5) {
        style.setFontLetterSpacing(range.at(3).toDouble());
        style.setFontLetterSpacingType(QFont::SpacingType(range.at(4).toInt()));
      }
      c.setPosition(b.position() + start);
      c.setPosition(c.position() + length, QTextCursor::KeepAnchor);
      c.mergeCharFormat(style);
    }
    for (auto run : meta["ruby"].toArray()) {
      const auto range = run.toArray();
      const int start = range.at(0).toInt(), length = range.at(1).toInt();
      if (start < 0 || length < 1 || start > b.length() - 1 - length || range.at(2).toString().isEmpty())
        continue;
      c.setPosition(b.position() + start);
      c.setPosition(c.position() + length, QTextCursor::KeepAnchor);
      Ruby::apply(c, {range.at(2).toString(), range.at(3).toString()});
    }
    for (auto run : meta["escaped"].toArray()) {
      const auto range = run.toArray();
      const int start = range.at(0).toInt(), length = range.at(1).toInt();
      if (start < 0 || length < 1 || start >= b.length() - length)
        continue;
      c.setPosition(b.position() + start);
      c.setPosition(c.position() + length, QTextCursor::KeepAnchor);
      QTextCharFormat literal;
      literal.setProperty(InlineMeta::Escaped, true);
      c.mergeCharFormat(literal);
    }
    for (auto run : meta["inline"].toArray()) {
      const auto range = run.toArray();
      int start = range.at(0).toInt(), length = range.at(1).toInt();
      if (start < 0 || length < 1 || start >= b.length() - length)
        continue;
      c.setPosition(b.position() + start);
      c.setPosition(c.position() + length, QTextCursor::KeepAnchor);
      QTextCharFormat fixed;
      fixed.setFontFixedPitch(true);
      if (range.size() >= 5 && range.at(2).isBool()) {
        fixed.setProperty(InlineMeta::FamilySet, range.at(2).toBool());
        fixed.setProperty(InlineMeta::Family, range.at(3).toString());
        fixed.setProperty(InlineMeta::PointSize, range.at(4).toDouble());
      }
      if (range.size() >= 6)
        fixed.setProperty(MonoMeta::Family, range.at(5).toString());
      c.mergeCharFormat(fixed);
    }
    for (auto run : meta["sizes"].toArray()) {
      const auto range = run.toArray();
      const int start = range.at(0).toInt(), length = range.at(1).toInt();
      const double points = range.at(2).toDouble();
      if (start < 0 || length <= 0 || start > b.length() - 1 - length || points <= 0)
        continue;
      c.setPosition(b.position() + start);
      c.setPosition(c.position() + length, QTextCursor::KeepAnchor);
      QTextCharFormat size;
      size.setFontPointSize(points);
      c.mergeCharFormat(size);
    }
    // Both channels address the same UTF-16 object slots. A broken
    // record or two competing claims must never default to slot zero.
    const auto images=meta["images"].toArray(), formulas=meta["formulas"].toArray();
    QSet<int> claimed,duplicates;
    auto indexObjects=[&](const QJsonArray &records) {
      for (const auto &record:records) {
        const auto at=record.toArray().at(0).toInt(-1);
        if (claimed.contains(at)) duplicates.insert(at);
        claimed.insert(at);
      }
    };
    indexObjects(images);
    indexObjects(formulas);
    auto selectObject=[&](const QJsonArray &range) {
      const int start=range.at(0).toInt(-1);
      if (start<0 || start>=b.length()-1 || duplicates.contains(start) ||
          doc->characterAt(b.position()+start)!=QChar::ObjectReplacementCharacter) return false;
      c.setPosition(b.position()+start);
      c.setPosition(c.position()+1,QTextCursor::KeepAnchor);
      return c.charFormat().isImageFormat();
    };
    for (auto run : images) {
      const auto range=run.toArray();
      if (range.size()<3 || !selectObject(range)) continue;
      auto imageFormat=c.charFormat();
      if (!range.at(1).toString().isEmpty())
        imageFormat.setProperty(ImageMeta::Original, range.at(1).toString());
      if (range.at(2).toDouble())
        imageFormat.setProperty(ImageMeta::Rotation, range.at(2).toDouble());
      if (range.size() >= 6 && range.at(5).toInt())
        imageFormat.setProperty(ImageMeta::ExplicitSize, range.at(5).toInt());
      if (range.size() >= 5 && range.at(3).toDouble() > 0) {
        imageFormat.setProperty(ImageMeta::WantedWidth, range.at(3).toDouble());
        imageFormat.setProperty(ImageMeta::WantedHeight, range.at(4).toDouble());
      }
      c.setCharFormat(imageFormat);
    }
    for (auto run : formulas) {
      const auto range=run.toArray();
      if (range.size()<6 || !range.at(1).isString() || !range.at(2).isBool() || !selectObject(range)) continue;
      auto imageFormat = c.charFormat().toImageFormat();
      const QString source = range.at(1).toString();
      const bool display = range.at(2).toBool();
      const double fs = range.at(3).toDouble();
      const double w10 = range.at(4).toDouble();
      const double h10 = range.at(5).toDouble();
      imageFormat.setProperty(FormulaMeta::Source, source);
      imageFormat.setProperty(FormulaMeta::Display, display);
      imageFormat.setProperty(FormulaMeta::FontSize, fs > 0 ? fs : 11.0);
      if (fs == 0)
        imageFormat.setProperty(FontMeta::AutoSize, true);
      imageFormat.setProperty(FormulaMeta::WidthAt10, w10);
      imageFormat.setProperty(FormulaMeta::HeightAt10, h10);
      FormulaMeta::readColors(imageFormat, range, 6);
      if (fs > 0 && w10 > 0 && h10 > 0) {
        imageFormat.setWidth(w10 * fs / 10.0);
        imageFormat.setHeight(h10 * fs / 10.0);
      }
      imageFormat.clearProperty(ZoomMeta::ImageWidth);
      imageFormat.clearProperty(ZoomMeta::ImageHeight);
      imageFormat.clearProperty(ImageMeta::WantedWidth);
      imageFormat.clearProperty(ImageMeta::WantedHeight);
      c.setCharFormat(imageFormat);
    }
    for (const auto &run : meta["webColors"].toArray()) {
      const auto range = run.toArray();
      const int from = range.at(0).toInt(-1), to = range.at(1).toInt(-1);
      if (from < 0 || to <= from || to >= b.length())
        continue;
      c.setPosition(b.position() + from);
      c.setPosition(b.position() + to, QTextCursor::KeepAnchor);
      QTextCharFormat native;
      native.setProperty(WebMeta::LocalColors, true);
      c.mergeCharFormat(native);
    }
    for (auto run : meta["fontQueues"].toArray()) {
      const auto range = run.toArray();
      int start = range.at(0).toInt(), length = range.at(1).toInt();
      if (start < 0 || length < 1 || start >= b.length() - length)
        continue;
      c.setPosition(b.position() + start);
      c.setPosition(c.position() + length, QTextCursor::KeepAnchor);
      QTextCharFormat format;
      QStringList queue;
      for (const auto &value : range.at(2).toArray())
        queue << value.toString();
      if (range.at(2).isArray())
        format.setProperty(FontMeta::Queue, queue);
      if (range.at(3).isString())
        format.setProperty(FontMeta::English, range.at(3).toString());
      c.mergeCharFormat(format);
    }
  }
  // Also repair paragraphs with no Guidance metadata (plain body text).
  for (auto b = doc->begin(); b.isValid(); b = b.next()) {
    const auto f = LayoutMeta::logicalSpacing(b.blockFormat());
    if (f != b.blockFormat())
      QTextCursor(b).setBlockFormat(f);
  }
  doc->clearUndoRedoStacks();
  return true;
}
} // namespace RichDocument
