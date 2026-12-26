#pragma once
#include "storage/preferences.h"
#include "editor/cursorhost.h"
#include "editor/prosewindow.h"
#include <optional>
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
  void addActions(QMenu &menu, Rendering::BodyEdit *page, const Issue &issue);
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
  QString language;
  bool useDisk = false, dirty = true, running = false;
  std::optional<Rendering::ProseWindow> window;
  QList<Issue> results;
  void cancel(bool clearCache = false);
public:
  Engine();
  ~Engine() override;
  std::function<void(const QString &)> finished;
  const QList<Issue> &issues() const { return results; }
  std::function<void()> invalidated;
  bool pending() const { return dirty; }
  void edited(const Rendering::ProseChange &change);
  void check(const Rendering::ProseWindow &window, const QString &language, bool disk = false, bool force = false);
  void stop();
};
static_assert(!std::is_invocable_v<decltype(&Engine::check), Engine &, QTextDocument *, const QString &, bool, bool>,
              "Grammar checks may not acquire whole-document access");
} // namespace GrammarCheck
