// Measurement worker for zoom_benchmark.py. Only GuidanceBench includes
// this file. Each side starts with its own application and font caches.
#include "tests/probe.h"
#include <QCryptographicHash>
#include <QJsonArray>
#include <QJsonDocument>
#include <QJsonObject>
#include <cstdio>

namespace zoom_benchmark {
static QString digest(QByteArrayView data) {
  return QString::fromLatin1(QCryptographicHash::hash(data, QCryptographicHash::Sha256).toHex());
}

static int reply(const QJsonObject &result) {
  const auto json = QJsonDocument(result).toJson(QJsonDocument::Compact);
  std::fwrite(json.constData(), 1, size_t(json.size()), stdout);
  std::fputc('\n',stdout);
  return result.contains("error") ? 2 : 0;
}

int run(int argc, char **argv) {
#if defined(QT_FORCE_ASSERTS) || !defined(NDEBUG)
  return reply({{"error","Use a Release build of GuidanceBench"}});
#endif
  configureFontRendering();
  QApplication app(argc, argv);
  QTemporaryDir temp;
  QFile input;
  if (!temp.isValid() || !input.open(stdin, QIODevice::ReadOnly))
    return reply({{"error","Missing isolated profile or input"}});
  const auto request = QJsonDocument::fromJson(input.readAll()).object();
  const QString source = request.value("markdown").toString();
  const QString anchor = request.value("anchor").toString();
  if (source.isEmpty() || anchor.isEmpty())
    return reply({{"error","Provide a document and one unique visible anchor"}});
  dataDirectory() = temp.path();
  initializePreferences(preferences());
  preferences().setValue("fontSize",12);
  preferences().setValue("codeWrap","scroll");
  preferences().setValue("codeBlockShading",true);
  preferences().setValue("codeLineNumbers",true);
  Editor editor;
  editor.resize(924,684);
  editor.show();
  auto *page = dynamic_cast<WritingPage *>(editor.findChild<QTextEdit *>());
  if (!page) return reply({{"error","Missing body editor"}});
  auto *viewport = page->viewport();
  auto &view = page->viewpoint();
  auto settle = [&] { app.processEvents(); app.processEvents(); };
  editor.loadFile(source,{});
  page->setFocus();
  settle();
  auto *doc = page->document();
  auto at = doc->find(anchor, 0, QTextDocument::FindCaseSensitively);
  if (at.isNull() || !doc->find(anchor, at.selectionEnd(), QTextDocument::FindCaseSensitively).isNull())
    return reply({{"error","Anchor missing or not unique"}});
  at.clearSelection();
  auto locate = [&] {
    Rendering::Viewpoint::locate(*page, at, Rendering::Landing::BlockTop);
    settle();
  };
  locate();
  QPointingDevice pad("touchpad", 99, QInputDevice::DeviceType::TouchPad,
                      QPointingDevice::PointerType::Finger,QInputDevice::Capability::Position,5,0);
  auto gesture = [&](Qt::NativeGestureType type, qreal delta = 0.) {
    const QPoint center = viewport->rect().center();
    QNativeGestureEvent pinch(type, &pad, 2, center, viewport->mapTo(&editor, center),
                              viewport->mapToGlobal(center), delta, {});
    QApplication::sendEvent(viewport,&pinch);
    return pinch.isAccepted();
  };
  gesture(Qt::BeginNativeGesture);
  for (int i=0; i<10; ++i) { gesture(Qt::ZoomNativeGesture,.08); settle(); }
  gesture(Qt::EndNativeGesture);
  locate();
  int maximum = 0, offset = 0;
  for (auto *bar : viewport->findChildren<QScrollBar *>("codeScrollBar")) {
    // The code can be visible while its track is just below the canvas.
    if (bar->maximum() <= maximum) continue;
    maximum = bar->maximum();
    view.scrollCode(bar,maximum/3);
    offset = bar->value();
  }
  settle();

  const auto raw = doc->toRawText();
  const auto box = page->cursorRect(at);
  const auto visible = view.visibleBlocks();
  int code = 0, monospace = 0, repairs = 0;
  for (auto b=doc->findBlockByNumber(visible.first); b.isValid() && b.blockNumber()<visible.end; b=b.next()) {
    if (Markdown::sourceLine(b)) ++repairs;
    else if (Markdown::code(b)) ++code;
    else for (auto it=b.begin(); !it.atEnd(); ++it)
      if (it.fragment().charFormat().fontFixedPitch()) { ++monospace; break; }
  }
  QJsonObject report{
      {"version",GUIDANCE_VERSION}, {"qt",qVersion()}, {"platform",app.platformName()},
      {"dpr",viewport->devicePixelRatioF()}, {"logicalDpi",viewport->logicalDpiY()},
      {"viewportWidth",viewport->width()}, {"viewportHeight",viewport->height()},
      {"codeFamily",codeFontFamily()}, {"bodyFamily",doc->defaultFont().families().join(",")},
      {"sourceUnits",qint64(source.size())}, {"sourceSha256",digest(source.toUtf8())},
      {"textUnits",qint64(raw.size())}, {"textCharacters",qint64(raw.toUcs4().size())},
      {"textSha256",digest(raw.toUtf8())}, {"paragraphs",doc->blockCount()},
      {"anchorRow",at.blockNumber()}, {"anchorPosition",at.position()},
      {"anchorX",box.x()}, {"anchorY",box.y()}, {"initialZoom",view.displayZoom()},
      {"codeRows",code}, {"inlineRows",monospace}, {"repairRows",repairs},
      {"codeOffset",offset}, {"codeMaximum",maximum}, {"windowed",view.windowed()}};
  QJsonArray frames;
  auto invalid = [&](const char *reason) {
    report["error"] = reason;
    report["frames"] = frames;
    return reply(report);
  };
  if (!view.windowed() || !visible.contains(at.blockNumber()) || !viewport->rect().intersects(box))
    return invalid("No shared visible anchor in windowed layout");
  if (repairs || (request.value("code").toBool() ? (!code || !offset) : (code || monospace || maximum)))
    return invalid("Incorrect visible owners or no scrolling code track");
  const auto version = doc->revision();
  gesture(Qt::BeginNativeGesture);
  for (int i=0; i<48; ++i) {
    const double delta = i/12%2 ? -.08 : .08;
    LayoutTrace::Sample work;
    qint64 handler, elapsed;
    bool accepted;
    {
      QScopedValueRollback<LayoutTrace::Sample *> trace(LayoutTrace::current,&work);
      work.event.start();
      accepted = gesture(Qt::ZoomNativeGesture,delta);
      handler = work.event.nsecsElapsed();
      settle();
      elapsed = work.event.nsecsElapsed();
    }
    const auto factor = view.displayZoom();
    frames.append(QJsonObject{
        {"delta",delta}, {"zoom",factor}, {"handlerNs",handler},
        {"firstPaintNs",work.firstPaint}, {"paintNs",work.paint}, {"settledNs",elapsed},
        {"leaves",work.leaves}, {"grids",work.grids}, {"clones",work.clones},
        {"fullTexts",work.fullTexts}, {"partitions",work.partitions}});
    if (!accepted || work.firstPaint<=0 || work.firstPaint>elapsed || page->document()!=doc ||
        doc->revision()!=version || work.clones || work.fullTexts || work.partitions || !view.windowed())
      return invalid("Missed paint, changed document or global work");
  }
  gesture(Qt::EndNativeGesture);
  settle();
  if (editor.currentMarkdown()!=source || doc->toRawText()!=raw)
    return invalid("Zoom changed source or body");
  report["frames"] = frames;
  return reply(report);
}
} // namespace zoom_benchmark
