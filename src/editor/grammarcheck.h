#pragma once
#include <QMap>
#include <QSettings>
#include <QTextBlock>
#include <QTextCursor>
#include <QThread>
#include <QTimer>
#include <functional>
class QMenu;
class QTextEdit;

namespace GrammarCheck {
struct Issue {
  int start, end;
  QString message, text;
  QMap<QString, QString> rules;
  QStringList suggestions;
};

class Exclusions {
  struct Local {
    QString text, rule;
    QTextCursor range; // A null cursor means all occurrences in this document.
  };
  QList<Local> local;
  QSettings &settings;
public:
  explicit Exclusions(QSettings &prefs) : settings(prefs) {}
  std::function<void()> changed;
  void clearDocument() { local.clear(); }
  QList<Issue> filter(const QList<Issue> &issues);
  void addActions(QMenu &menu, QTextEdit *page, const Issue &issue);
  void manage(QWidget *parent);
};

QString detect(QStringView sentence);
QStringList command();
void loadLanguages(QMenu *menu, const QString &selected, std::function<void(QString)> changed);

class Worker;
class Engine : public QObject {
  QThread thread;
  Worker *worker = nullptr;
  quint64 generation = 0;
  QTimer snapshotTimer;
  QString prose, language;
  bool useDisk = false, rebuild = false;
  QTextBlock block;
  void snapshot();
  void submit(const QString &text, const QString &language);
public:
  Engine();
  ~Engine() override;
  std::function<void(const QList<Issue> &, const QString &)> finished;
  void check(QTextDocument *doc, const QString &language, bool disk = false, bool force = false);
  void stop(bool clearCache = true);
};
} // namespace GrammarCheck
