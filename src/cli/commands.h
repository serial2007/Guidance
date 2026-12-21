#pragma once
#include <QtCore>

class QWidget;

namespace Cli {
struct Command {
  QString group, name, arguments, options, description, example;
  bool window() const { return group == "窗口"; }
  bool book() const { return !window() && group != "通用"; }
  bool target() const { return arguments.startsWith("路径") && !window(); }
  QStringList flags() const;
  QString usage() const;
};
const QList<Command> &commands();
QString helpText(const QString &name = {});
QJsonObject capabilities();
void showGuide(QWidget *parent);
} // namespace Cli
