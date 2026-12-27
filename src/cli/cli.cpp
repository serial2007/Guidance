#include "cli/cli.h"
#include "cli/commands.h"
#include "document/dictionary.h"
#include "storage/mdstore.h"
#include <QDir>
#include <QLocalServer>
#include <QLocalSocket>
#include <cstdio>
#ifdef Q_OS_WIN
#include <fcntl.h>
#include <io.h>
#include <qt_windows.h>
#endif

namespace Cli {
namespace {
constexpr int maxRequest = 8 << 20;
QString registry() {
  return QStandardPaths::writableLocation(QStandardPaths::AppLocalDataLocation) + "/windows";
}
QString endpoint(const QString &id) {
#ifdef Q_OS_WIN
  return "Guidance-" + id;
#else
  return registry() + '/' + id + "/cli";
#endif
}
QByteArray line(const QJsonObject &data) {
  return QJsonDocument(data).toJson(QJsonDocument::Compact) + '\n';
}
QJsonObject send(const QString &id, const QJsonObject &request) {
  static const QRegularExpression valid(R"(^[0-9]+-[a-zA-Z0-9]{6}$)");
  if (!valid.match(id).hasMatch())
    return fail("窗口 ID 无效。", 2);
  const auto bytes = line(request);
  if (bytes.size() > maxRequest)
    return fail("窗口命令超过 8 MiB。");
  QLocalSocket socket;
  socket.connectToServer(endpoint(id));
  if (!socket.waitForConnected(1000))
    return fail("窗口不可用。", 3);
  socket.write(bytes);
  QDeadlineTimer deadline(request["command"] == "status" ? 2000 : 30000);
  while (!socket.canReadLine()) {
    if (deadline.hasExpired() || !socket.waitForReadyRead(int(deadline.remainingTime()))) {
      if (!socket.canReadLine())
        return fail("未收到窗口回复，请检查执行结果。");
    }
  }
  auto result = QJsonDocument::fromJson(socket.readLine()).object();
  if (!result.contains("ok"))
    return fail("窗口回复无效。");
  result["window"] = id;
  return result;
}
QJsonObject execute(const QStringList &args, const QString &defaultDir, const Handler &offline,
                    bool inBatch = false, bool includePrivate = false) {
  QCommandLineParser parser;
  const QStringList valued{"notebook","window","root","parent","owner","limit","offset",
                           "text","input","if-match","anchor","file","path","line","start","end",
                           "standalone","html-input","if-html-match","mount"};
  for (const auto &key : valued)
    parser.addOption(QCommandLineOption(key, {}, "value"));
  for (const auto &key : {"private","secret","top","mkdir","stdin","all","titles","exact","case-sensitive",
                          "done","todo","toggle","recursive","html","raw","words","rebuild","clear-private"})
    parser.addOption(QCommandLineOption(key));
  if (!parser.parse(args))
    return fail("参数无效或缺少参数值，请查看 Guidance --cli help。", 2);
  auto words = parser.positionalArguments();
  auto cmd = words.isEmpty() ? QString() : words.takeFirst();
  if (cmd == "file" || cmd == "path") cmd = "locate";
  if (cmd == "files") cmd = "list";
  if (cmd == "notebook") cmd = "info";
  const bool live = parser.isSet("window");
  const auto &all = commands();
  auto spec = std::find_if(all.begin(), all.end(), [&](const Command &c) {
    return c.name == cmd && c.window() == live;
  });
  if (spec == all.end() || cmd == "help")
    return fail("未知命令或作用范围错误，请查看 Guidance --cli help。", 2);
  const int selectors = parser.isSet("file") + parser.isSet("path") + parser.isSet("standalone");
  if (selectors > 1 || (parser.isSet("standalone") && parser.isSet("notebook")))
    return fail("请选择唯一的词条或独立文件。", 2);
  const bool select = spec->target() && selectors;
  if (spec->arguments.split(' ', Qt::SkipEmptyParts).size() != words.size() + int(select) ||
      words.contains(QString()))
    return fail("命令或参数数量不正确，请查看 Guidance --cli help。", 2);
  if (select)
    words.prepend(QString());
  // Mounted entries use Qt paths as lookup keys. Keep titles, search
  // terms and the Markdown payload verbatim.
  if (spec->target() && !words.isEmpty())
    words[0] = QDir::fromNativeSeparators(words.first());
  QJsonObject request{{"command", cmd}, {"arg", words.value(0)}, {"second", words.value(1)}};
  const auto allowed = spec->flags();
  if (includePrivate && allowed.contains("private"))
    request["private"] = true;
  for (const auto &key : parser.optionNames()) {
    if (!allowed.contains(key) || parser.optionNames().count(key) > 1)
      return fail("不适用或重复的参数：--" + key, 2);
    if (valued.contains(key)) {
      const auto value = parser.value(key);
      if (value.isEmpty() && key != "text")
        return fail("参数为空：--" + key, 2);
      const bool entryPath = key == "owner" || key == "parent" || key == "root";
      request[key] = entryPath ? QDir::fromNativeSeparators(value) : value;
    } else {
      request[key] = true;
    }
  }
  const int targets = parser.isSet("parent") + parser.isSet("owner") + parser.isSet("top");
  if (request.value("path").toString().endsWith(".md.html", Qt::CaseInsensitive) ||
      request.value("standalone").toString().endsWith(".html", Qt::CaseInsensitive)) {
    if (cmd != "read" && cmd != "write" && cmd != "locate")
      return fail("排版文件仅支持 read、write 和 locate。", 2);
    request["html"] = true;
  }
  if (request.value("html").toBool() + parser.isSet("raw") + parser.isSet("html-input") > 1 ||
      (request.value("html").toBool() && (parser.isSet("start") || parser.isSet("end"))))
    return fail("不能组合使用 HTML、原始正文和分行选项。", 2);
  if (targets > 1 || (cmd == "move" && targets == 0))
    return fail("请指定唯一的目标位置。", 2);
  if (cmd == "init" && !parser.isSet("notebook"))
    return fail("新建日记本需要 --notebook。", 2);
  if (parser.isSet("secret") && !request["private"].toBool())
    return fail("新建私密词条需要 --private。", 2);
  if (inBatch && (cmd == "batch" || parser.isSet("stdin")))
    return fail("子命令不能嵌套 batch 或读取标准输入。", 2);
  const int states = parser.isSet("done") + parser.isSet("todo") + parser.isSet("toggle");
  if (states > 1 || (cmd == "task" && (!parser.isSet("line") || states != 1)))
    return fail("请用 --line 指定任务行，并选用 --done、--todo 或 --toggle。", 2);
  if (cmd == "select" && !parser.isSet("start"))
    return fail("请指定 --start。", 2);
  for (const auto *key : {"line","start","end","limit","offset"}) {
    if (!request.contains(key))
      continue;
    bool ok = false;
    const int n = request[key].toString().toInt(&ok);
    if (!ok || n < 0 || (!n && !live && QByteArrayView(key) != "offset") ||
        (QByteArrayView(key) == "limit" && n > 100000))
      return fail(QString("数值无效：--") + key, 2);
  }
  if (parser.isSet("end") && parser.value("end").toInt() < parser.value("start").toInt())
    return fail("结束位置不能早于起始位置。", 2);
  const int inputs = parser.isSet("text") + parser.isSet("input") + parser.isSet("stdin");
  if (inputs > 1 || (allowed.contains("text") && cmd != "create" && !inputs))
    return fail("请用 --text、--input 或 --stdin 指定一份正文。", 2);
  if (parser.isSet("input") || parser.isSet("stdin")) {
    QByteArray bytes;
    if (parser.isSet("stdin")) {
      // QFile can report ReadError at normal EOF on a Windows pipe.
      // Read the stream directly and distinguish EOF from a failed read.
      char buffer[16384];
      while (const auto n = std::fread(buffer, 1, sizeof buffer, stdin))
        bytes.append(buffer, qsizetype(n));
      if (std::ferror(stdin) || !std::feof(stdin))
        return fail("无法读取标准输入。");
    } else {
      QFile file(parser.value("input"));
      if (!file.open(QIODevice::ReadOnly))
        return fail("无法读取输入文件。");
      bytes = file.readAll();
      if (file.error() != QFile::NoError)
        return fail("无法读取输入文件。");
    }
    if (!bytes.isValidUtf8() || bytes.contains('\0'))
      return fail("需要有效的 UTF-8 文本。", 2);
    request["text"] = QString::fromUtf8(bytes);
    request.remove("input");
  }
  if (cmd == "commands")
    return success(capabilities());
  if (cmd == "lookup") {
    const auto text = request["text"].toString();
    const int offset = request["offset"].toString().toInt();
    if (offset > text.size() || (offset < text.size() && text.at(offset).isLowSurrogate()))
      return fail("光标位置超出文本或切分了字符。", 2);
    const auto entry = parser.isSet("offset") ? Dictionary::lookup(text, offset)
                                               : Dictionary::lookup(text, 0, 0, text.size());
    return success({{"found", entry.found}, {"surface", entry.surface}, {"start", entry.start},
                    {"length", entry.length}, {"headword", entry.headword}, {"reading", entry.reading},
                    {"surfaceReading", entry.surfaceReading}, {"pos", entry.pos}, {"gloss", entry.gloss}});
  }
  if (cmd == "batch") {
    const auto jobs = QJsonDocument::fromJson(request["text"].toString().toUtf8()).array();
    if (jobs.isEmpty() || jobs.size() > 256)
      return fail("batch 需要 1 到 256 个 JSON 参数数组。", 2);
    QList<QStringList> parsed;
    for (const auto &job : jobs) {
      if (job.toArray().isEmpty())
        return fail("子命令须为非空参数数组。", 2);
      QStringList argv{"--cli"};
      for (const auto &word : job.toArray()) {
        if (!word.isString() || word.toString().contains(QChar::Null))
          return fail("子命令参数须为字符串。", 2);
        argv << word.toString();
      }
      parsed.append(argv);
    }
    QJsonArray results;
    qint64 size = 0;
    for (const auto &argv : std::as_const(parsed)) {
      auto result = execute(argv, request["notebook"].toString(defaultDir), offline,
                            true, request["private"].toBool());
      size += line(result).size();
      if (size > MdStore::MaxBytes)
        result = fail("批处理输出超过 64 MiB，请分批执行。");
      results.append(result);
      if (!result["ok"].toBool()) {
        auto error = fail(result["error"].toString(), result["code"].toInt(1));
        error["failed"] = results.size() - 1;
        error["results"] = results;
        return error;
      }
    }
    return success({{"results",results}});
  }
  if (cmd == "windows") {
    QJsonArray results;
    for (const auto &id : QDir(registry()).entryList(QDir::Dirs | QDir::NoDotAndDotDot | QDir::NoSymLinks)) {
      const auto status = send(id, {{"command","status"},{"private",request["private"].toBool()}});
      if (status["ok"].toBool())
        results.append(status);
    }
    return success({{"windows", results}});
  }
  if (live)
    return send(parser.value("window"), request);
  const QFileInfo location(request["notebook"].toString(defaultDir));
  request["notebook"] = location.isFile() && location.fileName() == "notebook.json"
                          ? location.absolutePath() : QDir(location.absoluteFilePath()).absolutePath();
  if (parser.isSet("standalone")) {
    auto file = request["standalone"].toString();
    if (request["html"].toBool() && file.endsWith(".html", Qt::CaseInsensitive))
      file.chop(5);
    const QFileInfo info(file);
    if (!info.isFile() || info.isSymLink() || info.canonicalFilePath().isEmpty() ||
        !QStringList{"md","txt","markdown"}.contains(info.suffix().toLower()))
      return fail("请指定现有的独立 Markdown 或 TXT 文件。", 3);
    request["standalone"] = info.canonicalFilePath();
    const auto book = MdStore::notebookForFile(info.canonicalFilePath(), request["notebook"].toString());
    if (!book.isEmpty()) {
      request["notebook"] = book;
      request["path"] = request.take("standalone");
    }
  }
  return offline(request);
}
void setupStreams() {
#ifdef Q_OS_WIN
  // GUI-subsystem builds have no console when launched interactively. Leave
  // redirected standard streams alone (including subprocess pipes).
  if (_fileno(stdout) < 0 && AttachConsole(ATTACH_PARENT_PROCESS))
    std::freopen("CONOUT$", "w", stdout);
  if (_fileno(stdin) >= 0)
    _setmode(_fileno(stdin), _O_BINARY);
  if (_fileno(stdout) >= 0)
    _setmode(_fileno(stdout), _O_BINARY);
#endif
}
bool writeOutput(const QByteArray &bytes) {
  return std::fwrite(bytes.constData(), 1, bytes.size(), stdout) == size_t(bytes.size());
}
} // namespace

int printVersion(bool json) {
  setupStreams();
  const auto bytes = json ? line(success({{"version", GUIDANCE_VERSION}}))
                          : QByteArray(GUIDANCE_VERSION) + '\n';
  return writeOutput(bytes) ? 0 : 1;
}

int run(const QStringList &args, const QString &defaultDir, const Handler &offline) {
  setupStreams();
  if (args.size() == 1 || QStringList{"help","--help","-h"}.contains(args.at(1))) {
    const auto help = helpText(args.value(2));
    if (help.isEmpty() || args.size() > 3)
      return writeOutput(line(fail("未找到命令帮助。", 2))) ? 2 : 1;
    return writeOutput(help.toUtf8()) ? 0 : 1;
  }
  const auto result = execute(args, defaultDir, offline);
  if (result["htmlStatus"] == "disabled")
    std::fprintf(stderr, "%s\n", qPrintable(result["warning"].toString()));
  if (!writeOutput(line(result)))
    return 1;
  return result["ok"].toBool() ? 0 : result["code"].toInt(1);
}

// One local endpoint per window. The registry contains no document names or
// contents. Only the client reads files/stdin; the window handles editor verbs.
void listen(QObject *owner, Handler handle) {
  if (!QDir().mkpath(registry()))
    return;
  auto dir = std::make_shared<QTemporaryDir>(registry() + "/" + QString::number(QCoreApplication::applicationPid()) + "-XXXXXX");
  if (!dir->isValid())
    return;
  auto *server = new QLocalServer(owner);
  server->setSocketOptions(QLocalServer::UserAccessOption);
  if (!server->listen(endpoint(QFileInfo(dir->path()).fileName()))) {
    delete server;
    return;
  }
  QObject::connect(server, &QLocalServer::newConnection, server, [server, dir, handle] {
    while (auto *socket = server->nextPendingConnection()) {
      socket->setReadBufferSize(maxRequest + 1);
      QObject::connect(socket, &QLocalSocket::disconnected, socket, &QObject::deleteLater);
      QTimer::singleShot(30000, socket, &QLocalSocket::abort);
      auto receive = [socket, handle, done = false]() mutable {
        if (done)
          return;
        if (socket->bytesAvailable() > maxRequest)
          return socket->abort();
        if (!socket->canReadLine())
          return;
        done = true;
        const auto request = QJsonDocument::fromJson(socket->readLine()).object();
        socket->write(line(handle(request)));
        socket->disconnectFromServer();
      };
      if (socket->canReadLine())
        receive();
      else
        QObject::connect(socket, &QLocalSocket::readyRead, socket, receive);
    }
  });
}
} // namespace Cli
