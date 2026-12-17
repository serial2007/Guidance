#define main appMain
#include "main.cpp"
#undef main
#include <iostream>
int main(int argc,char**argv){
 QTemporaryDir cfg;qputenv("XDG_CONFIG_HOME",cfg.path().toUtf8());QTemporaryDir data;qputenv("XDG_DATA_HOME",data.path().toUtf8());QApplication app(argc,argv);app.setApplicationName("Test");
 QString dir=QDir("build/tmp/actual-copy").absolutePath();dataDirectory()=dir;Diary d(dir);if(!d.start())return 1;d.show();app.processEvents();
 Tree*tree=nullptr;for(auto*w:d.findChildren<QTreeWidget*>())if((tree=dynamic_cast<Tree*>(w)))break;
 Item*entry=nullptr;for(int i=0;i<tree->topLevelItemCount();++i)if(tree->topLevelItem(i)->text(0)=="何意味")entry=tree->topLevelItem(i);tree->setCurrentItem(entry);app.processEvents();
 auto*page=static_cast<WritingPage*>(d.findChild<QTextEdit*>());auto*doc=page->document();
 std::cerr<<"baseUrl="<<doc->baseUrl().toString().toStdString()<<"\n";
 for(auto b=doc->begin();b.isValid();b=b.next())for(auto it=b.begin();!it.atEnd();++it){auto f=it.fragment().charFormat();if(f.isImageFormat()){auto img=f.toImageFormat();std::cerr<<"img name='"<<img.name().toStdString()<<"' w="<<img.width()<<" h="<<img.height()<<"\n";}}
 QString html=doc->toHtml();
 int pos=0;while((pos=html.indexOf("<img",pos))>=0){int end=html.indexOf(">",pos);std::cerr<<"htmlimg: "<<html.mid(pos,end-pos+1).toStdString()<<"\n";pos=end+1;}
 // replicate export html
 QString result=html;
 for(auto b=doc->begin();b.isValid();b=b.next())for(auto i=b.begin();!i.atEnd();++i){auto format=i.fragment().charFormat();if(!format.isImageFormat())continue;auto src=format.toImageFormat().name();if(!src.startsWith("assets/"))continue;QFile imageFile(doc->baseUrl().resolved(QUrl(src)).toLocalFile());if(imageFile.open(QIODevice::ReadOnly)){QString rep="src=\"data:image/png;base64,"+QString::fromLatin1(imageFile.readAll().toBase64())+"\"";result.replace("src=\""+src+"\"",rep);}}
 std::cerr<<"datauri count="<<result.count("data:image/png;base64")<<"\n";
 QFile out("build/tmp/export-test.html");out.open(QIODevice::WriteOnly);out.write(result.toUtf8());out.close();
 for(auto b=doc->begin();b.isValid();b=b.next())for(auto i=b.begin();!i.atEnd();++i){auto format=i.fragment().charFormat();if(!format.isImageFormat())continue;QString src=format.toImageFormat().name().trimmed();if(src.isEmpty()||src.startsWith("data:",Qt::CaseInsensitive))continue;QUrl url(src);QUrl resolved=url.isRelative()?doc->baseUrl().resolved(url):url;if(!resolved.isLocalFile())continue;QImage image(resolved.toLocalFile());if(!image.isNull()){doc->addResource(QTextDocument::ImageResource,url,image);doc->addResource(QTextDocument::ImageResource,resolved,image);}}
 QPrinter pdf(QPrinter::HighResolution);pdf.setOutputFormat(QPrinter::PdfFormat);pdf.setOutputFileName("build/tmp/export-test.pdf");doc->print(&pdf);std::cerr<<"pdf state="<<int(pdf.printerState())<<" exists="<<QFile::exists("build/tmp/export-test.pdf")<<"\n";
 d.close();return 0;
}
