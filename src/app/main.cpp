#include "app/notebookwindow.h"

static void configureFontRendering() {
#ifdef Q_OS_LINUX
  // Qt's FreeType engine otherwise stops synthesizing bold at 64 px.
  // Keep the same weight across zoom levels for families without a bold face.
  if (!qEnvironmentVariableIsSet("QT_NO_SYNTHESIZED_BOLD_LIMIT"))
    qputenv("QT_NO_SYNTHESIZED_BOLD_LIMIT", "1");
#endif
}

static QString resolveDataDirectory() {
  const QString key = preferences().value("dataLocation", "home").toString();
  return QDir::cleanPath(dataDirForLocationKey(key));
}

static QString documentArgument(const QStringList &args) {
  for (const auto &arg : args.sliced(1)) {
    if (arg.startsWith('-'))
      continue;
    const QFileInfo file(arg);
    if (file.isFile() || file.isDir())
      return file.absoluteFilePath();
  }
  return {};
}

int main(int argc, char **argv) {
  const bool cli = argc > 1 && QByteArrayView(argv[1]) == "--cli";
  if (argc == (cli ? 3 : 2) && QByteArrayView(argv[argc - 1]) == "--version")
    return Cli::printVersion(cli);
  // Keep Qt from interpreting literal input such as "--text -style" as a
  // toolkit option. CLI commands never connect to the desktop on Linux.
#ifdef Q_OS_LINUX
  if (cli)
    qputenv("QT_QPA_PLATFORM", "offscreen");
#endif
  configureFontRendering();
  int qtArgc = cli ? 1 : argc;
  QApplication app(qtArgc, argv);
  app.setApplicationName("Guidance");
  app.setApplicationVersion(GUIDANCE_VERSION);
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
      if (request["command"] == "notebooks") {
        QStringList paths{resolveDataDirectory()};
        paths += RecentFiles(preferences(), {}).notebookPaths();
        paths.removeDuplicates();
        QJsonArray books;
        for (const auto &dir : std::as_const(paths)) {
          const auto index = QDir(dir).absoluteFilePath("notebook.json");
          books.append(QJsonObject{{"path",dir},{"index",index},{"default",books.isEmpty()},
                                   {"available",QFileInfo(index).isFile()}});
        }
        return Cli::success({{"notebooks",books}});
      }
      const auto result = Cli::notebook(request, [](QString &body, const SourceFormat::Origins &origins) {
        if (origins.rich.isEmpty() || origins.runs.isEmpty())
          return QString();
        Editor editor;
        editor.setNotebookDirectory(dataDirectory());
        return editor.sourceCache(body, origins);
      }, NotebookWindow::exportCommand);
      if (request["command"] == "init" && result["ok"].toBool())
        RecentFiles(preferences(), {}).visit("notebook:" + dataDirectory());
      return result;
    });
    Formula::shutdown();
    return code;
  }
  systemStyleName() = QApplication::style()->objectName();
  AppCache::reapLocks();
  const auto formulas = AppCache::directory("formulas");
  if (!formulas.isEmpty())
    QThreadPool::globalInstance()->start([formulas] { AppCache::accountFormula(QDir(formulas), 0); });
  const auto grammar = AppCache::directory("grammar");
  if (!grammar.isEmpty())
    QThreadPool::globalInstance()->start([grammar] {
      AppCache::accountGenerated<AppCache::Generated::Grammar>(QDir(grammar), 0);
    });
#ifdef Q_OS_WIN
  app.setWindowIcon(QFileIconProvider().icon(QFileInfo(app.applicationFilePath())));
#elif defined(Q_OS_LINUX)
  app.setDesktopFileName("Guidance");
  app.setWindowIcon(QIcon(":/icons/breeze/kwrite.svg"));
#endif
  initializePreferences(preferences());
  applyInterfaceStyle(preferences().value("style", "Fusion").toString());
  applyCursorBlink(preferences().value("cursorBlink", true).toBool());
  dataDirectory() = resolveDataDirectory();
  const auto argument = documentArgument(app.arguments());
  const QString dir = QFileInfo(argument).isDir() ? QFileInfo(argument).canonicalFilePath() : dataDirectory();
  if (!QDir().mkpath(dir)) {
    QMessageBox::critical(nullptr, "无法创建数据目录", dir);
    return 1;
  }
  // Longer documents automatically use the viewport. Keep the explicit
  // flags for forcing the same path even on tiny test documents.
  const bool windowedRead = app.arguments().contains(QStringLiteral("--windowed-read"));
  if (app.arguments().contains(QStringLiteral("--windowed")))
    qputenv("GUIDANCE_WINDOWED_EDIT", "1");
  if (windowedRead)
    qputenv("GUIDANCE_WINDOWED_READ", "1");
  {
    // At cold start there is no exposed notebook backing store yet. Expose
    // only this progress surface before creating the editor. Never dispatch
    // queued editor commands during a document transaction.
    std::unique_ptr<QWidget> splash;
    std::unique_ptr<DocumentProgress::Scope> startup;
    const QFileInfo input(argument);
    if (input.isFile() && input.size() >= 4*1024*1024) {
      splash = std::make_unique<QWidget>(nullptr, Qt::SplashScreen);
      splash->setAttribute(Qt::WA_QuitOnClose, false);
      splash->setWindowTitle("Guidance");
      auto *layout = new QVBoxLayout(splash.get());
      layout->addWidget(new QLabel("正在打开 " + input.fileName().left(48).toHtmlEscaped()));
      layout->addSpacing(100);
      splash->resize(420, 146);
      splash->show();
      app.processEvents(QEventLoop::ExcludeUserInputEvents | QEventLoop::ExcludeSocketNotifiers);
      startup = std::make_unique<DocumentProgress::Scope>("正在打开文件…", 0, splash.get());
    }
    if (!NotebookWindow::openWindow(dir, argument, {}, {}, windowedRead))
      return 1;
  }
  const int result = app.exec();
  Formula::shutdown();
  return result;
}
