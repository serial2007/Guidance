#pragma once
#include "storage/preferences.h"
#include <QMap>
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
  PreferenceStore settings;
public:
  explicit Exclusions(PreferenceStore prefs) : settings(prefs) {}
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
struct Passage {
  int start, end; // Document offsets, including the last paragraph separator.
  QString text;
};
class Engine : public QObject {
  QThread thread;
  Worker *worker = nullptr;
  quint64 generation = 0;
  QTimer snapshotTimer;
  QString language;
  bool useDisk = false, rebuild = false, full = true, running = false;
  QList<Passage> dirty;
  QList<Issue> results;
  qsizetype passage = 0;
  QTextBlock block;
  void snapshot();
  void submit();
  void cancel(bool clearCache = false);
public:
  Engine();
  ~Engine() override;
  std::function<void(const QString &)> finished;
  const QList<Issue> &issues() const { return results; }
  bool pending() const { return full || !dirty.isEmpty(); }
  void edited(QTextDocument *doc, int pos, int removed, int added, const QTextBlock &old);
  void check(QTextDocument *doc, const QString &language, bool disk = false, bool force = false);
  void stop();
};
} // namespace GrammarCheck
