#pragma once
#include <QByteArray>
#include <QtGlobal>
#include <cstdint>
#include <vector>

class QTextDocument;
class QString;

// Native channel. No replay objects, model memory or expected values.
// Compiled into the observation build only. The receiver owns the records.
namespace GuidanceObservation {
struct Field {
  std::uint64_t sequence;
  std::uint32_t site;
  std::uintptr_t object;
  bool complete;
  QByteArray value;
};
struct Invocation {
  std::uint32_t function;
  std::uint64_t first, past;
  Field entry, exit;
  bool returned;
};
struct Instruction {
  std::uint32_t site, width;
  std::uint64_t control;
  std::vector<std::uint64_t> words;
};
struct Comparison { Field left, right; };
struct Capture {
  std::vector<Comparison> comparisons;
  std::vector<Invocation> calls;
  std::vector<Instruction> instructions;
  bool interrupted=false;
};
class Session {
  Capture *previous;
public:
  explicit Session(Capture &capture) noexcept;
  ~Session();
  Session(const Session &)=delete;
  Session &operator=(const Session &)=delete;
};
}
extern "C" void guidance_observe_comparison(std::uint32_t site,const QTextDocument *left,
                                               const QTextDocument *right) noexcept;
extern "C" void guidance_observe_word(std::uint32_t,std::uint32_t,std::uint64_t) noexcept;
extern "C" void guidance_observe_pc(std::uint32_t,std::uint32_t,std::uint64_t) noexcept;
extern "C" std::uint64_t guidance_observe_enter(std::uint32_t,std::uint32_t,
                                        const QTextDocument *,const QString *) noexcept;
extern "C" void guidance_observe_exit(std::uint64_t token,std::uint32_t,std::uint32_t,
                                       const QTextDocument *,const QString *) noexcept;

// Available only from GuidanceObserved. The caller supplies a live Editor
// on its GUI thread and owns the returned capture. No automatic file I/O.
extern "C" int guidance_capture_codec(void *editor, GuidanceObservation::Capture *result) noexcept;
// Record actual commands in the observation binary, without forcing a
// synthetic document-wide export. The caller owns the GUI-thread scope.
extern "C" int guidance_capture_region(void (*operation)(void *),void *context,
                                       GuidanceObservation::Capture *result) noexcept;
// Export only on explicit request, in the caller's memory. The packet
// contains document data, not the result of the application's comparator.
extern "C" bool guidance_capture_packet(const GuidanceObservation::Capture *capture,
                                        QByteArray *packet) noexcept;
