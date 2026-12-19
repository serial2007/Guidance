#include "cli/cli.h"
#include "storage/mdstore.h"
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
const char help[] = R"(用法：Guidance --cli 命令 [参数] [选项]
日记本（默认上次打开的日记本，--notebook 目录 可指定）：
  init --notebook 目录             新建空日记本
  list [--root ID]                 列出词条、路径和 ID
  search 关键词 [--root ID] [--titles] [--exact] [--case-sensitive]
  read ID                          读取 Markdown 和 revision
  create 标题 [--parent ID | --owner ID] [--secret] [正文]
  write ID 正文 | append ID 正文    覆盖或原样追加 Markdown
  replace ID 原文 正文 [--all]      精确替换，默认要求原文唯一
  rename ID 新标题 | move ID (--parent ID | --owner ID | --top)
  export 文件.zip [--root ID] | export 文件.epub --root ID
窗口（使用 --window 窗口ID）：
  windows                          列出运行中的窗口，无需指定 ID
  status | read | open ID [--anchor 锚点] | find 文本 | source | render
  insert 正文 | append 正文 | undo | redo | save
正文：--text 文本、--stdin 或 --input UTF-8文件，三选一。
--parent 同栏父词条；--owner 二级词条所属的一级词条；--top 移至一级根目录。
--private 显式使用私密视图，窗口还须已开启私密视图。--secret 新建私密词条。
list/search 支持 --offset N --limit N（默认 100）。--exact 关闭简繁通用。
修改正文可加 --if-match revision 防止覆盖新版本。窗口编辑可撤销，save 保存。
成功和错误均输出一行 UTF-8 JSON。退出码：0 成功，1 执行失败，2 参数有误，3 未找到，4 冲突。
)";
QJsonObject execute(const QStringList &args, const QString &defaultDir, const Handler &offline) {
  QCommandLineParser parser;
  for (const auto &key : {"notebook","window","root","parent","owner","limit","offset",
                          "text","input","if-match","anchor"})
    parser.addOption(QCommandLineOption(key, {}, "value"));
  for (const auto &key : {"private","secret","top","stdin","all","titles","exact","case-sensitive"})
    parser.addOption(QCommandLineOption(key));
  if (!parser.parse(args))
    return fail("参数无效或缺少参数值，请查看 Guidance --cli help。", 2);
  auto words = parser.positionalArguments();
  const auto cmd = words.isEmpty() ? QString() : words.takeFirst();
  const bool live = parser.isSet("window");
  static const QHash<QString, int> disk{{"init",0},{"list",0},{"search",1},{"read",1},{"create",1},
      {"write",1},{"append",1},{"replace",2},{"rename",2},{"move",1},{"export",1},{"windows",0}};
  static const QHash<QString, int> window{{"status",0},{"read",0},{"open",1},{"find",1},{"source",0},
      {"render",0},{"insert",0},{"append",0},{"undo",0},{"redo",0},{"save",0}};
  if ((live ? window : disk).value(cmd, -1) != words.size() || words.contains(QString()))
    return fail("命令或参数数量不正确，请查看 Guidance --cli help。", 2);
  QJsonObject request{{"command", cmd}, {"arg", words.value(0)}, {"second", words.value(1)}};
  QStringList allowed{"private"};
  if (live)
    allowed << "window";
  else if (cmd != "windows")
    allowed << "notebook";
  if (cmd == "open")
    allowed << "anchor";
  if (cmd == "list" || cmd == "search")
    allowed << "root" << "limit" << "offset";
  if (cmd == "search")
    allowed << "titles";
  if (cmd == "search" || cmd == "find")
    allowed << "exact" << "case-sensitive";
  if (cmd == "export")
    allowed << "root";
  if (cmd == "create" || cmd == "move")
    allowed << "parent" << "owner" << (cmd == "create" ? "secret" : "top");
  if (cmd == "replace")
    allowed << "all";
  const bool edit = cmd == "write" || cmd == "append" || cmd == "replace" || cmd == "insert";
  if (edit)
    allowed << "if-match";
  if (edit || cmd == "create")
    allowed << "text" << "input" << "stdin";
  for (const auto &key : parser.optionNames()) {
    if (!allowed.contains(key) || parser.optionNames().count(key) > 1)
      return fail("不适用或重复的参数：--" + key, 2);
    if (!parser.values(key).isEmpty()) {
      const auto value = parser.value(key);
      if (value.isEmpty() && key != "text")
        return fail("参数为空：--" + key, 2);
      request[key] = value;
    } else {
      request[key] = true;
    }
  }
  const int targets = parser.isSet("parent") + parser.isSet("owner") + parser.isSet("top");
  if (targets > 1 || (cmd == "move" && targets == 0))
    return fail("请指定唯一的目标位置。", 2);
  if (cmd == "init" && !parser.isSet("notebook"))
    return fail("新建日记本需要 --notebook。", 2);
  if (parser.isSet("secret") && !parser.isSet("private"))
    return fail("新建私密词条需要 --private。", 2);
  const int inputs = parser.isSet("text") + parser.isSet("input") + parser.isSet("stdin");
  if (inputs > 1 || (edit && !inputs))
    return fail("请用 --text、--input 或 --stdin 指定一份正文。", 2);
  if (parser.isSet("input") || parser.isSet("stdin")) {
    QFile file(parser.value("input"));
    if (!(parser.isSet("stdin") ? file.open(stdin, QIODevice::ReadOnly) : file.open(QIODevice::ReadOnly)))
      return fail("无法读取输入文件。");
    const auto bytes = file.read(MdStore::MaxBytes + 1);
    if (file.error() != QFile::NoError || bytes.size() > MdStore::MaxBytes || !bytes.isValidUtf8() || bytes.contains('\0'))
      return fail("需要不超过 64 MiB 的 UTF-8 文本。", 2);
    request["text"] = QString::fromUtf8(bytes);
    request.remove("input");
  }
  if (cmd == "windows") {
    QJsonArray results;
    for (const auto &id : QDir(registry()).entryList(QDir::Dirs | QDir::NoDotAndDotDot | QDir::NoSymLinks)) {
      const auto status = send(id, {{"command","status"},{"private",parser.isSet("private")}});
      if (status["ok"].toBool())
        results.append(status);
    }
    return success({{"windows", results}});
  }
  if (live)
    return send(parser.value("window"), request);
  request["notebook"] = QDir(parser.isSet("notebook") ? parser.value("notebook") : defaultDir).absolutePath();
  return offline(request);
}
} // namespace

int run(const QStringList &args, const QString &defaultDir, const Handler &offline) {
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
  if (args.size() == 1 || QStringList{"help","--help","-h"}.contains(args.at(1))) {
    std::fputs(help, stdout);
    return 0;
  }
  const auto result = execute(args, defaultDir, offline);
  const auto bytes = line(result);
  if (std::fwrite(bytes.constData(), 1, bytes.size(), stdout) != size_t(bytes.size()))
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
