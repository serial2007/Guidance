#pragma once
#include "editor/choicebox.h"
#include "document/sourceformat.h"
#include <QtWidgets>
#include <atomic>
#include <optional>

// Only immutable values cross the thread boundary. A search never owns a tree
// item, editor or lock, and results are resolved by path again on activation.
class LibrarySearch : public QWidget {
public:
  struct Page {
    QString id, file, title;
    bool hidden, implicit;
    std::optional<QString> draft;
  };
  struct Hit {
    QString id, title, preview, match;
    int line, occurrence;
  };
  using Project = SourceFormat::CursorMap (*)(const QString &);
  using Pages = QList<Page>;
  enum Scope { Notebook, Atlas, Subtree, Current };
  std::function<QPair<QString, QString>(Scope)> scopeTarget;
  std::function<bool(Pages &, const QString &, bool)> snapshot;
  std::function<void()> visibilityChanged;
  QMenu *options = new QMenu(this);
  std::function<void(const Hit &)> navigate;
  LibrarySearch(QMainWindow *parent, Project project);
  QTextCursor locate(const Hit &hit, QTextDocument *document, bool source) const;
  ~LibrarySearch() override;
  void openBook(const QDir &book, bool privateView, bool privateIndex);
  void invalidate();
  void resetResults();
  std::function<void(bool)> privateChanged;

private:
  const Project project;
  void hideEvent(QHideEvent *event) override;
  void chooseScope(int index);
  ChoiceBox *scope = new ChoiceBox;
  QString rootId;
  QDir book;
  QLineEdit *input = new QLineEdit;
  QTreeWidget *results = new QTreeWidget;
  QLabel *status = new QLabel;
  QAction *includePrivate, *indexPrivate, *caseSensitive, *variants, *words, *titles;
  Pages catalog;
  std::shared_ptr<std::atomic_bool> cancelled;
  std::shared_ptr<std::atomic_bool> indexStop;
  bool indexing = false;
  bool searchedVariants = true, searchedCase = false;
  void clearMatches();
  void search();
  void updateIndex(bool rebuild, bool purge = false);
  void activate(QTreeWidgetItem *item);
};
