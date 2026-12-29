#pragma once
#include <QCoreApplication>
#include <QHash>
#include <QSet>
#include <QSettings>
#include <algorithm>
#include <utility>

// QSettings::setValue may write on the next event loop turn, even without
// sync(). The application therefore keeps a shared, in-memory change set.
// Only changed keys are submitted at shutdown, preserving unrelated updates
// from other processes. Independently supplied stores retain Qt semantics.
class PreferenceStore final {
  struct Pending {
    QHash<QString, QVariant> values;
    QSet<QString> removed;
    bool deleted(QString key) const {
      if (removed.isEmpty()) return false;
      for (;;) {
        if (removed.contains(key)) return true;
        const auto slash = key.lastIndexOf('/');
        if (slash < 0) return removed.contains(QString());
        key.truncate(slash);
      }
    }
  };
  QSettings &settings;
  Pending *pending = nullptr;
  friend PreferenceStore &preferences();
  PreferenceStore(QSettings &store, Pending &changes) : settings(store), pending(&changes) {}

public:
  PreferenceStore(QSettings &store) : settings(store) {}
  QString fileName() const { return settings.fileName(); }
  QStringList allKeys() const {
    auto keys = settings.allKeys();
    if (!pending) return keys;
    keys.removeIf([&](const QString &key) { return pending->deleted(key) || pending->values.contains(key); });
    keys.append(pending->values.keys());
    std::sort(keys.begin(), keys.end());
    return keys;
  }
  QVariant value(const QString &key, const QVariant &fallback = {}) const {
    if (pending) {
      const auto it = pending->values.constFind(key);
      if (it != pending->values.cend()) return *it;
      if (pending->deleted(key)) return fallback;
    }
    return settings.value(key, fallback);
  }
  bool contains(const QString &key) const {
    if (pending && pending->values.contains(key)) return true;
    return (!pending || !pending->deleted(key)) && settings.contains(key);
  }
  void setValue(const QString &key, const QVariant &value) {
    if (pending)
      pending->values.insert(key, value);
    else
      settings.setValue(key, value);
  }
  void setZoom(bool source, double value) {
    setValue(source ? QStringLiteral("sourceZoomFactor") : QStringLiteral("bodyZoomFactor"), value);
  }
  void remove(const QString &key) {
    if (!pending) return settings.remove(key);
    pending->removed.insert(key);
    const auto prefix = key + '/';
    pending->values.removeIf([&](QHash<QString, QVariant>::iterator it) {
      return key.isEmpty() || it.key() == key || it.key().startsWith(prefix);
    });
  }
  void adoptGroup(const QString &from, const QString &to) {
    if (from == to || contains(to) || !contains(from)) return;
    setValue(to, value(from));
    const auto prefix = from + '/';
    for (const auto &key : allKeys()) {
      if (!key.startsWith(prefix)) continue;
      const auto next = to + key.mid(from.size());
      if (!contains(next)) setValue(next, value(key));
    }
    remove(from);
  }
  // A refresh imports other processes' preferences without committing
  // this process's pending changes.
  void refresh() { settings.sync(); }
  void sync() {
    if (pending) {
      for (const auto &group : std::as_const(pending->removed))
        settings.remove(group);
      for (auto it = pending->values.cbegin(); it != pending->values.cend(); ++it)
        settings.setValue(it.key(), it.value());
      pending->removed.clear();
      pending->values.clear();
    }
    settings.sync();
  }
};
static_assert(!std::is_convertible_v<PreferenceStore &, QSettings &>,
              "A view must not write the preference file directly");

inline PreferenceStore &preferences() {
  static QSettings settings(QSettings::IniFormat, QSettings::UserScope, "Guidance", "preferences");
  static PreferenceStore::Pending changes;
  static PreferenceStore store(settings, changes);
  // One commit after the last window has closed. A cancelled close or
  // the closing of one of several windows does not publish preferences.
  static const bool atExit = [] {
    qAddPostRoutine([] { store.sync(); });
    return true;
  }();
  Q_UNUSED(atExit);
  return store;
}
