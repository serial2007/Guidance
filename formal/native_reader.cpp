// A read-only witness from the real reader, never an input to Rocq.
#include "document/formula.h"
#include <QJsonArray>
#include <QJsonDocument>
#include <QTextStream>

static QJsonObject read(const QString &text) {
  QTextDocument doc;
  doc.setLayoutEnabled(false);
  doc.setUndoRedoEnabled(false);
  if (Formula::mayHaveFormula(text)) {
    Formula::readMarkdown(&doc,text,[](const QString &tex,bool display,double) {
      QTextImageFormat image;
      image.setName("formula");
      image.setProperty(FormulaMeta::Source,tex);
      image.setProperty(FormulaMeta::Display,display);
      return image;
    },{},Formula::ReadMode::Metadata);
  } else Markdown::read(&doc,text);

  int errors=0, code=0, cells=0, headers=0, rules=0;
  bool bold=false, italic=false, strike=false, underline=false, mono=false, ruby=false;
  bool quote=false, list=false, task=false, sup=false, sub=false;
  QJsonArray objects,damaged,grids,styles;
  const auto tables=Markdown::tables(&doc);
  for (const auto *table:tables) {
    cells+=table->rows()*table->columns();
    grids.append(QJsonArray{table->rows(),table->columns()});
  }
  QStringList links;
  for (auto b=doc.begin();b.isValid();b=b.next()) {
    // One mask per UTF-16 position, including spaces and object anchors.
    for (auto it=b.begin();!it.atEnd();++it) {
      const auto part=it.fragment();
      const auto f=part.charFormat();
      const int bits=Markdown::sourceLine(b) ? 0 :
          int(f.fontWeight()>=QFont::Bold) + 2*f.fontItalic() + 4*f.fontStrikeOut() +
          8*(f.fontUnderline() && !f.isAnchor()) + 16*(f.fontFixedPitch() || Markdown::code(b)) +
          32*(f.verticalAlignment()==QTextCharFormat::AlignSuperScript) +
          64*(f.verticalAlignment()==QTextCharFormat::AlignSubScript);
      for (const auto ch:part.text())
        if (ch!=QChar::LineSeparator && ch!=QChar::ParagraphSeparator && ch!=u'\n') styles.append(bits);
    }
    if (Markdown::sourceLine(b)) { ++errors;damaged.append(b.text());continue; }
    if (Markdown::code(b)) {++code;continue;}
    const auto bf=b.blockFormat();
    if (Markdown::horizontalRule(b)) ++rules;
    if (bf.headingLevel()) ++headers;
    quote|=bf.intProperty(QTextFormat::BlockQuoteLevel)>0;
    list|=bool(b.textList());
    task|=bf.marker()!=QTextBlockFormat::MarkerType::NoMarker;
    for(auto it=b.begin();!it.atEnd();++it) {
      const auto frag=it.fragment();
      const auto f=frag.charFormat();
      // Qt coalesces equal adjacent image formats in one fragment.
      for (int i=0;f.isImageFormat() && i<frag.length();++i) {
        if (f.hasProperty(FormulaMeta::Source))
          objects.append(QJsonArray{f.boolProperty(FormulaMeta::Display)?2:1,f.stringProperty(FormulaMeta::Source)});
        else objects.append(QJsonArray{3,f.toImageFormat().name()});
      }
      if (!f.anchorHref().isEmpty() && !links.contains(f.anchorHref())) links.append(f.anchorHref());
      if (!bf.headingLevel()) bold|=f.fontWeight()>=QFont::Bold;
      italic|=f.fontItalic();
      strike|=f.fontStrikeOut();
      underline|=f.fontUnderline() && !f.isAnchor();
      mono|=f.fontFixedPitch();
      ruby|=f.hasProperty(Ruby::Reading);
      sup|=f.verticalAlignment()==QTextCharFormat::AlignSuperScript;
      sub|=f.verticalAlignment()==QTextCharFormat::AlignSubScript;
    }
  }
  return {{"summary",QJsonArray{errors,int(tables.size()),cells,code,headers,rules,
          int(quote),int(list),int(task),int(bold),int(italic),int(strike),int(underline),int(mono),
          int(ruby),int(sup),int(sub)}},{"errors",damaged},{"objects",objects},{"grids",grids},
          {"links",QJsonArray::fromStringList(links)},{"styles",styles},{"text",doc.toPlainText()}};
}
int main(int argc,char **argv) {
  QApplication app(argc,argv);
  QFile input;
  if (!input.open(stdin,QIODevice::ReadOnly)) return 1;
  const auto cases=QJsonDocument::fromJson(input.readAll());
  if (!cases.isArray()) return 2;
  QJsonArray results;
  for (auto value:cases.array()) {
    if (!value.isString()) return 3;
    results.append(read(value.toString()));
  }
  QTextStream out(stdout);
  out << QString::fromUtf8(QJsonDocument(results).toJson(QJsonDocument::Compact));
}
