#pragma once
#include <QCoreApplication>
#include <QHash>
#include <QSettings>
#include <QThreadPool>
#include <array>
#include <atomic>
#include <optional>

// QSettings serializes all instances for an INI file under one mutex, even
// reads. Remember keys as the GUI reads them, not by scanning the profile.
// During a write only, a warm read can use the last observed value. A miss
// still consults Qt (including fallbacks). Explicit sync reloads external edits.
class PreferenceStore final {
  static QString zoomKey(bool source) {
    return source ? QStringLiteral("sourceZoomFactor") : QStringLiteral("bodyZoomFactor");
  }
  struct ZoomWrites {
    const QString path;
    QHash<QString, std::optional<QVariant>> observed;
    std::atomic<int> pending{0};
    std::array<std::atomic<bool>, 2> failed{{false, false}};
    std::array<double, 2> latest{};
    QThreadPool queue;

    explicit ZoomWrites(QString file) : path(std::move(file)) {
      queue.setMaxThreadCount(1);
    }
    void drain() {
      if (pending.load())
        queue.waitForDone();
    }
    ~ZoomWrites() { drain(); }
    void write(bool source, double value) {
      QSettings out(path, QSettings::IniFormat);
      out.setValue(zoomKey(source), value);
      out.sync();
      failed[source] = out.status() != QSettings::NoError;
    }
    void submit(bool source, double value) {
      latest[source] = value;
      observed.insert(zoomKey(source), QVariant(value));
      ++pending;
      // Each step owns a work item and an explicit sync. A single worker
      // preserves command order even when the disk is slower than input.
      queue.start([this, source, value] {
        write(source, value);
        --pending;
      });
    }
  };
  QSettings &settings;
  ZoomWrites *zoom = nullptr;
  friend PreferenceStore &preferences();
  PreferenceStore(QSettings &store, ZoomWrites &writes) : settings(store), zoom(&writes) {}

  std::optional<QVariant> read(const QString &key) const {
    if (zoom) {
      if (zoom->pending.load()) {
        const auto it = zoom->observed.constFind(key);
        if (it != zoom->observed.cend())
          return *it;
      }
      for (bool source : {false, true})
        if (zoom->failed[source] && key == zoomKey(source))
          return QVariant(zoom->latest[source]);
    }
    std::optional<QVariant> result = settings.value(key);
    if (!result->isValid() && !settings.contains(key))
      result.reset();
    if (zoom)
      zoom->observed.insert(key, result);
    return result;
  }
  void beforeChange(const QString &key, bool removeGroup) {
    if (!zoom)
      return;
    zoom->drain();
    for (bool source : {false, true})
      if (key == zoomKey(source) || (removeGroup && key.isEmpty()))
        zoom->failed[source] = false;
    if (removeGroup)
      zoom->observed.clear();
    else
      zoom->observed.remove(key);
  }
public:
  // An independently supplied QSettings retains its original synchronous API.
  // Copies of the application handle share the same read state and write queue.
  PreferenceStore(QSettings &store) : settings(store) {}
  QString fileName() const { return settings.fileName(); }
  QStringList allKeys() const {
    if (zoom)
      zoom->drain();
    return settings.allKeys();
  }
  QVariant value(const QString &key, const QVariant &fallback = {}) const {
    return read(key).value_or(fallback);
  }
  bool contains(const QString &key) const { return read(key).has_value(); }
  // Older Windows profiles hashed the spelling passed at launch. Move a
  // known legacy key and its children once, never scan unrelated preferences.
  void adoptGroup(const QString &from, const QString &to) {
    if (from == to || contains(to) || !contains(from))
      return;
    beforeChange(from, true);
    settings.beginGroup(from);
    const auto children = settings.allKeys();
    settings.endGroup();
    settings.setValue(to, settings.value(from));
    for (const auto &child : children) {
      const auto key = to + '/' + child;
      if (!settings.contains(key))
        settings.setValue(key, settings.value(from + '/' + child));
    }
    settings.remove(from);
  }
  void setValue(const QString &key, const QVariant &value) {
    beforeChange(key, false);
    settings.setValue(key, value);
  }
  void remove(const QString &key) {
    beforeChange(key, true);
    settings.remove(key);
  }
  void sync() {
    if (zoom) {
      zoom->drain();
      for (bool source : {false, true})
        if (zoom->failed[source])
          zoom->write(source, zoom->latest[source]);
      zoom->observed.clear();
    }
    settings.sync();
  }
  void setZoom(bool source, double value) {
    if (zoom)
      zoom->submit(source, value);
    else
      settings.setValue(zoomKey(source), value);
  }
};
static_assert(!std::is_convertible_v<PreferenceStore &, QSettings &>,
              "Settings consumers must not bypass pending zoom writes");

inline PreferenceStore &preferences() {
  static QSettings settings(QSettings::IniFormat, QSettings::UserScope, "Guidance", "preferences");
  static PreferenceStore::ZoomWrites writes(settings.fileName());
  static PreferenceStore store(settings, writes);
  // Runs even for command-line invocations and probes that skip app.exec().
  static const bool drainAtExit = [] {
    qAddPostRoutine([] { writes.drain(); });
    return true;
  }();
  Q_UNUSED(drainAtExit);
  return store;
}
