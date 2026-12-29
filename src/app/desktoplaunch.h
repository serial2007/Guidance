#pragma once
#include <QDesktopServices>
#include <QFileInfo>
#include <QProcess>
#include <QStandardPaths>
#include <QUrl>

namespace DesktopLaunch {
// A detached process still belongs to the caller's systemd unit. A viewer
// must outlive Guidance independently, including when the desktop stops it.
inline bool start(const QString &program, const QStringList &args) {
  const auto binary = QStandardPaths::findExecutable(program);
  if (binary.isEmpty()) return false;
#ifdef Q_OS_LINUX
  const auto runtime = qEnvironmentVariable("XDG_RUNTIME_DIR");
  if (!runtime.isEmpty() && QFileInfo::exists(runtime + "/systemd/private")) {
    const auto runner = QStandardPaths::findExecutable("systemd-run");
    // Older versions do not support literal argv. Never let the manager
    // expand dollar signs in filenames, fragments or query strings.
    if (!runner.isEmpty()) {
      static const bool literal = [runner] {
        QProcess help;
        help.start(runner, {"--help"});
        return help.waitForFinished(500) && help.exitCode() == 0 &&
               help.readAllStandardOutput().contains("--expand-environment=");
      }();
      if (literal && QProcess::startDetached(runner,
          QStringList{"--user", "--scope", "--quiet", "--collect", "--expand-environment=no", "--", binary}
              + args))
        return true;
    }
  }
#endif
  return QProcess::startDetached(binary, args);
}
inline bool open(const QUrl &url) {
#ifdef Q_OS_LINUX
  if (url.isLocalFile()) {
    const auto target = url.hasFragment() || url.hasQuery() ? url.toString(QUrl::FullyEncoded) : url.toLocalFile();
    if (start(QStringLiteral("gio"), {"open", target})) return true;
  }
#endif
  return QDesktopServices::openUrl(url);
}
} // namespace DesktopLaunch
