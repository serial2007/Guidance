#pragma once
#include "document/sourceformat.h"
#include <QString>
#include <QStringEncoder>
#include <QStringDecoder>
#include <optional>
#include <type_traits>

namespace SourceEdit {
// Input is the encoded *content*. A U+FEFF moved to the first position
// would otherwise be consumed as the file signature on the next read.
// Exactly one header protects it. See formal/Signature.v.
inline QByteArray utf8Document(QByteArray content, bool bom) {
  if (bom || content.startsWith("\xef\xbb\xbf"))
    content.prepend("\xef\xbb\xbf",3);
  return content;
}

// Only a published document can mint a history endpoint.
class Encoded final {
  friend class Version;
  QByteArray data;
  explicit Encoded(QByteArray bytes) : data(std::move(bytes)) {
    if (!data.isEmpty() && !data.capacity()) data.detach();
  }
public:
  const QByteArray &bytes() const { return data; }
};
static_assert(!std::is_constructible_v<Encoded, QByteArray>);

class Version final {
  friend class Edit;
  SessionCache::Text source, cache;
  SourceFormat::PieceText spelling;
  Version(const QString &text, const QString &rich, const SourceFormat::PieceText &pieces)
      : source(text), cache(rich), spelling(pieces) { Q_ASSERT(spelling.size() == text.size()); }
  Version(const QString &text, const QString &rich)
      : source(SourceFormat::ownedText(text)), cache(SourceFormat::ownedText(rich)), spelling(source.get()) {}
public:
  const QString &text() const { return source.get(); }
  const QString &rich() const { return cache.get(); }
  void measure(SessionCache::Usage &usage) const {
    source.measure(usage);
    cache.measure(usage);
    spelling.measure(usage);
  }
  void park(SessionCache::Writer &writer) { source.park(writer); cache.park(writer); spelling.park(writer); }

  [[nodiscard]] std::optional<Encoded> encode(QStringConverter::Encoding encoding, bool bom,
                                                const QByteArray *original = nullptr) const {
    if (original) {
      QStringDecoder decoder(encoding, QStringConverter::Flag::Stateless);
      const QString decoded = decoder.decode(*original);
      if (!decoder.hasError() && decoded == text())
        return Encoded(*original);
    }
    auto flags = QStringConverter::Flags(QStringConverter::Flag::Stateless);
    if (bom && encoding != QStringConverter::Utf8)
      flags |= QStringConverter::Flag::WriteBom;
    QStringEncoder encoder(encoding, flags);
    QByteArray bytes = encoder.encode(text());
    if (encoder.hasError())
      return {};
    if (encoding == QStringConverter::Utf8)
      return Encoded(utf8Document(std::move(bytes),bom));
    return Encoded(std::move(bytes));
  }
};
static_assert(!std::is_constructible_v<Version, QString, QString> &&
              !std::is_default_constructible_v<Version> &&
              !std::is_assignable_v<decltype(std::declval<Version &>().text()), QString>,
              "History cannot manufacture or rewrite a source version");
} // namespace SourceEdit
