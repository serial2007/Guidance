#pragma once
#include "app/desktoplaunch.h"
#include <QDesktopServices>
#include <QDir>
#include <QMenu>
#include <QMessageBox>
#include <QUrl>
#ifdef Q_OS_WIN
#include <qt_windows.h>
#include <shlobj.h>
#elif defined(Q_OS_LINUX)
#include <QtDBus>
#endif

namespace FileManager {
inline void reveal(QWidget *parent, const QString &path) {
  const QFileInfo target(path);
  if (!target.exists()) {
    QMessageBox::warning(parent, "打开所在文件夹", "目标不存在：\n" + QDir::toNativeSeparators(path));
    return;
  }
  const auto openParent = [parent, directory = target.absolutePath()] {
    if (!DesktopLaunch::open(QUrl::fromLocalFile(directory)))
      QMessageBox::warning(parent, "打开所在文件夹", "无法打开目录：\n" + QDir::toNativeSeparators(directory));
  };
#ifdef Q_OS_WIN
  const auto native = QDir::toNativeSeparators(target.absoluteFilePath());
  if (auto *item = ILCreateFromPathW(reinterpret_cast<LPCWSTR>(native.utf16()))) {
    const auto result = SHOpenFolderAndSelectItems(item, 0, nullptr, 0);
    ILFree(item);
    if (SUCCEEDED(result))
      return;
  }
#elif defined(Q_OS_LINUX)
  auto call = QDBusMessage::createMethodCall("org.freedesktop.FileManager1",
      "/org/freedesktop/FileManager1", "org.freedesktop.FileManager1", "ShowItems");
  call << QStringList{QUrl::fromLocalFile(target.absoluteFilePath()).toString(QUrl::FullyEncoded)}
       << QString();
  auto *watcher = new QDBusPendingCallWatcher(QDBusConnection::sessionBus().asyncCall(call, 3000), parent);
  QObject::connect(watcher, &QDBusPendingCallWatcher::finished, parent,
                   [openParent](QDBusPendingCallWatcher *reply) {
    if (reply->isError())
      openParent();
    reply->deleteLater();
  });
  return;
#endif
  openParent();
}

inline void addRevealAction(QMenu &menu, QWidget *parent, const QString &path) {
  auto *action = menu.addAction("打开所在文件夹", parent, [parent, path] { reveal(parent, path); });
  action->setEnabled(!path.isEmpty());
  action->setStatusTip(path.isEmpty() ? QStringLiteral("请先保存词条") : QDir::toNativeSeparators(path));
}
} // namespace FileManager
