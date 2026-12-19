#include "app/notebookwindow.h"

static QString resolveDataDirectory() {
  const QString key = preferences().value("dataLocation", "home").toString();
  return QDir::cleanPath(dataDirForLocationKey(key));
}

static QString documentArgument(const QStringList &args) {
  for (const auto &arg : args.sliced(1)) {
    if (arg.startsWith('-'))
      continue;
    const QFileInfo file(arg);
    if (file.isFile())
      return file.absoluteFilePath();
  }
  return {};
}

int main(int argc, char **argv) {
  const bool cli = argc > 1 && QByteArrayView(argv[1]) == "--cli";
  // Keep Qt from interpreting literal input such as "--text -style" as a
  // toolkit option. CLI commands never connect to the desktop on Linux.
#ifdef Q_OS_LINUX
  if (cli)
    qputenv("QT_QPA_PLATFORM", "offscreen");
#endif
  int qtArgc = cli ? 1 : argc;
  QApplication app(qtArgc, argv);
  app.setApplicationName("Guidance");
  if (cli) {
    QStringList args;
#ifdef Q_OS_WIN
    int count = 0;
    auto **wide = CommandLineToArgvW(GetCommandLineW(), &count);
    for (int i = 1; i < count; ++i)
      args << QString::fromWCharArray(wide[i]);
    LocalFree(wide);
#else
    for (int i = 1; i < argc; ++i)
      args << QString::fromLocal8Bit(argv[i]);
#endif
    const auto code = Cli::run(args, resolveDataDirectory(), [](const QJsonObject &request) {
      dataDirectory() = request["notebook"].toString();
      return Cli::notebook(request, [](QString &body, const SourceFormat::Origins &origins) {
        body = SourceStyles::remapObjects(body, origins);
        if (origins.rich.isEmpty() || origins.runs.isEmpty())
          return QString();
        Editor editor;
        editor.setAssetDirectory(dataDirectory());
        return editor.sourceCache(body, origins);
      }, NotebookWindow::exportCommand);
    });
    Formula::shutdown();
    return code;
  }
  systemStyleName() = QApplication::style()->objectName();
#ifdef Q_OS_WIN
  app.setWindowIcon(QFileIconProvider().icon(QFileInfo(app.applicationFilePath())));
#endif
  initializePreferences(preferences());
  applyInterfaceStyle(preferences().value("style", "Fusion").toString());
  applyCursorBlink(preferences().value("cursorBlink", true).toBool());
  dataDirectory() = resolveDataDirectory();
  const QString dir = dataDirectory();
  if (!QDir().mkpath(dir)) {
    QMessageBox::critical(nullptr, "无法创建数据目录", dir);
    return 1;
  }
  if (!NotebookWindow::openWindow(dir, documentArgument(app.arguments())))
    return 1;
  Formula::prewarm();
  const int result = app.exec();
  Formula::shutdown();
  return result;
}
