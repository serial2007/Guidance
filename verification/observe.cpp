#include "observe.h"
#include "wire.h"
#include "document/markdownblocks.h"
#include <type_traits>
#include <stdexcept>
#include <algorithm>
#include <QDataStream>
#include <QIODevice>
#include <QTextDocument>
#include <QTextBlock>
#include <QTextList>
#include <QTextTable>

namespace GuidanceObservation {
namespace {
thread_local Capture *current=nullptr;
thread_local bool reading=false;

// Forward-only, self-delimiting Qt public observations. Do not infer
// document identity from a hash, formatted Markdown or the comparator.
void document(QDataStream &out,const QTextDocument &doc) {
  out << doc.toRawText() << doc.blockCount();
  for (const char *key : DocumentViewProperties::keys)
    out << doc.property(key);
  for (auto b=doc.begin(); b.isValid(); b=b.next()) {
    auto format=b.blockFormat();
    // QList<Ruby::Row> has no QVariant stream operator. Record the actual
    // installed geometry independently of the serializer and replay.
    const bool hasGrid=format.property(Ruby::Rows).metaType()==QMetaType::fromType<QList<Ruby::Row>>();
    out << b.position() << b.length() << b.text() << hasGrid;
    if (hasGrid) {
      const auto rows=Ruby::rows(format);
      format.clearProperty(Ruby::Rows);
      out << qint64(rows.size());
      for (const auto &row:rows) {
        auto keys=row.readingOffsets.keys();
        std::sort(keys.begin(),keys.end());
        out << row.top << row.baseline << row.height << qint64(keys.size());
        for (auto key:keys) out << key << row.readingOffsets.value(key);
      }
    }
    out << format << b.charFormat();
    auto *list=b.textList();
    out << bool(list);
    if (list)
      out << list->objectIndex() << list->itemNumber(b) << list->format();
    for (auto it=b.begin(); !it.atEnd(); ++it) {
      auto f=it.fragment();
      if (!f.isValid()) {
        out.setStatus(QDataStream::WriteFailed);
        return;
      }
      out << true << f.position() << f.length() << f.text() << f.charFormat();
    }
    out << false;
  }
  std::vector<const QTextFrame *> pending{doc.rootFrame()};
  while (!pending.empty()) {
    auto *frame=pending.back();
    pending.pop_back();
    const auto children=frame->childFrames();
    out << frame->firstPosition() << frame->lastPosition() << frame->frameFormat()
        << qint64(children.size());
    for (auto i=children.crbegin();i!=children.crend();++i) pending.push_back(*i);
    auto *table=qobject_cast<const QTextTable *>(frame);
    out << bool(table);
    if (!table) continue;
    out << table->rows() << table->columns();
    for (int r=0;r<table->rows();++r)
      for (int c=0;c<table->columns();++c) {
        const auto cell=table->cellAt(r,c);
        if (!cell.isValid()) {
          out.setStatus(QDataStream::WriteFailed);
          return;
        }
        out << cell.row() << cell.column() << cell.rowSpan() << cell.columnSpan()
            << cell.firstPosition() << cell.lastPosition() << cell.format();
      }
  }
}
Field read(std::uint32_t site,const QTextDocument *doc,const void *wire,bool completeWire=false) {
  Field field{current->instructions.size(),site,
              reinterpret_cast<std::uintptr_t>(doc ? static_cast<const void *>(doc) : wire),false,{}};
  if (bool(doc)==bool(wire)) return field;
  QDataStream out(&field.value,QIODevice::WriteOnly);
  out.setVersion(QDataStream::Qt_6_0);
  if (doc) document(out,*doc);
  else if (completeWire) {
    const auto &version=*static_cast<const Wire *>(wire);
    out << version.text << version.rich << version.base;
  } else out << *static_cast<const QString *>(wire);
  field.complete=out.status()==QDataStream::Ok;
  return field;
}
// The pointer words come from the independent SSA probes at function
// entry. The generated accessor checks the concrete C++ argument types,
// LLVM widths, copy calls and literal flags before emitting these reads.
static_assert(sizeof(std::uintptr_t)==sizeof(std::uint64_t));
static_assert(!std::is_trivially_copy_constructible_v<QTextBlock>);
template<class T> const T &referent(std::uint64_t address) {
  if (!address || address%alignof(T)) throw std::invalid_argument("invalid writer reference");
  return *reinterpret_cast<const T *>(std::uintptr_t(address));
}
const QTextBlock &blockAt(std::uint64_t address) {
  return referent<QTextBlock>(address);
}
const QTextDocument &documentAt(std::uint64_t address) {
  return referent<QTextDocument>(address);
}
const Markdown::CutSequence *edgesAt(std::uint64_t address) {
  return address ? &referent<Markdown::CutSequence>(address) : nullptr;
}
void writeEndpoint(QDataStream &out,const QTextBlock &b) {
  out << b.isValid();
  if (!b.isValid()) return;
  const auto *doc=b.document();
  out << quint64(reinterpret_cast<std::uintptr_t>(doc)) << doc->revision()
      << b.blockNumber() << b.position() << b.length() << b.text();
}
void readOwner(Invocation &c,std::uint64_t operand,
               const QTextBlock &first,const QTextBlock &last,
               bool pure,bool inCell,bool afterTable,bool full,bool styles,
               const Markdown::CutSequence *cuts) {
  auto &field=c.entry;
  field.object=operand;
  QDataStream out(&field.value,QIODevice::WriteOnly);
  out.setVersion(QDataStream::Qt_6_0);
  writeEndpoint(out,first);
  writeEndpoint(out,last);
  out << pure << inCell << afterTable << full << styles << bool(cuts);
  if (cuts) {
    for (const auto *part:{&cuts->before,&cuts->after}) {
      writeEndpoint(out,part->block);
      out << part->payload << part->withPrefix;
    }
  }
  field.complete=out.status()==QDataStream::Ok;
}
#include "owner-views.inc"

template<class F> void record(F f) noexcept {
  if (!current || current->interrupted || reading) return;
  reading=true;
  try { f(); }
  catch (...) { current->interrupted=true; }
  reading=false;
}
}
Session::Session(Capture &capture) noexcept : previous(current) {current=&capture;}
Session::~Session() {current=previous;}
}
using namespace GuidanceObservation;
extern "C" void guidance_observe_pc(std::uint32_t site,std::uint32_t width,std::uint64_t control) noexcept {
  record([&]{current->instructions.push_back({site,width,control,{}});});
}
// The PC marker has been emitted, but the instruction has not run.
// A sample's sequence is the index into the unfiltered instruction list.
extern "C" void guidance_observe_document(std::uint32_t site,const QTextDocument *doc) noexcept {
  record([&]{
    if (!doc || current->instructions.empty() || current->instructions.back().site!=site) {
      current->interrupted=true;
      return;
    }
    auto sample=read(site,doc,nullptr);
    sample.sequence=current->instructions.size()-1;
    current->snapshots.push_back(std::move(sample));
  });
}
extern "C" void guidance_observe_comparison(std::uint32_t site,const QTextDocument *left,
                                               const QTextDocument *right) noexcept {
  record([&]{
    if (!left || !right || current->instructions.empty() || current->instructions.back().site!=site) {
      current->interrupted=true;
      return;
    }
    current->comparisons.push_back({read(site,left,nullptr),read(site,right,nullptr)});
  });
}
extern "C" void guidance_observe_word(std::uint32_t site,std::uint32_t slot,
                                         std::uint64_t word) noexcept {
  record([&]{
    auto &xs=current->instructions;
    if (xs.empty() || xs.back().site!=site || xs.back().words.size()!=slot) {
      current->interrupted=true;
      return;
    }
    xs.back().words.push_back(word);
    if (!current->calls.empty()) {
      auto &inv=current->calls.back();
      if (inv.function==site && inv.first==xs.size()-1)
        observeOwner(inv,xs.back().words);
    }
  });
}
extern "C" std::uint64_t guidance_observe_enter(std::uint32_t fn,std::uint32_t site,
                                        const QTextDocument *doc,const void *wire) noexcept {
  std::uint64_t token=0;
  record([&]{
    current->calls.push_back({fn,current->instructions.size(),0,read(site,doc,wire,wire!=nullptr),{},false});
    token=current->calls.size();
  });
  return token;
}
extern "C" void guidance_observe_exit(std::uint64_t token,std::uint32_t fn,std::uint32_t site,
                                       const QTextDocument *doc,const void *wire) noexcept {
  record([&]{
    if (!token) return;
    auto &call=current->calls.at(token-1);
    if (call.function!=fn || call.returned) {current->interrupted=true;return;}
    call.exit=read(site,doc,wire,wire && fn==publisherSite);
    call.past=current->instructions.size();
    call.returned=true;
  });
}

extern "C" bool guidance_codec_entry(void *) asm(GUIDANCE_ABI_ROOT);
extern "C" int guidance_capture_disposable_editor(void *editor, Capture *result) noexcept {
  if (!editor || !result || current) return -1;
  *result=Capture{};
  Session session(*result);
  try {
    const bool equal=guidance_codec_entry(editor);
    return result->interrupted ? -1 : int(equal);
  } catch (...) {
    result->interrupted=true;
    return -1;
  }
}

extern "C" int guidance_capture_region(void (*operation)(void *),void *context,
                                       Capture *result) noexcept {
  if (!operation || !result || current) return -1;
  *result=Capture{};
  Session session(*result);
  try {
    operation(context);
    return result->interrupted ? -1 : 1;
  } catch (...) {
    result->interrupted=true;
    return -1;
  }
}
extern "C" bool guidance_capture_packet(const Capture *capture,QByteArray *packet) noexcept {
  if (!capture || !packet || current==capture) return false;
  try {
    QByteArray data;
    QDataStream stream(&data,QIODevice::WriteOnly);
    stream.setVersion(QDataStream::Qt_6_0);
    stream.setByteOrder(QDataStream::LittleEndian);
    static constexpr char schema[]="GDCA" GUIDANCE_IMAGE_ID;
    static_assert(sizeof(schema)==69);
    if (stream.writeRawData(schema,68)!=68) return false;
    stream << quint64(capture->interrupted) << quint64(capture->calls.size());
    auto write=[&](const Field &f) {
      stream << quint64(f.sequence) << quint64(f.site) << quint64(f.object)
             << quint64(f.complete) << quint64(f.value.size());
      for (qsizetype pos=0;pos<f.value.size();) {
        const auto n=int(qMin<qsizetype>(f.value.size()-pos,1<<20));
        if (stream.writeRawData(f.value.constData()+pos,n)!=n) {
          stream.setStatus(QDataStream::WriteFailed);
          return;
        }
        pos+=n;
      }
    };
    for (const auto &a:capture->calls) {
      stream << quint64(a.function) << quint64(a.first) << quint64(a.past)
             << quint64(a.returned);
      write(a.entry);
      write(a.exit);
    }
    stream << quint64(capture->comparisons.size());
    for (const auto &c:capture->comparisons) {
      write(c.left);
      write(c.right);
    }
    stream << quint64(capture->snapshots.size());
    for (const auto &view:capture->snapshots) write(view);
    stream << quint64(capture->instructions.size());
    for (const auto &i:capture->instructions) {
      stream << quint64(i.site) << quint64(i.width) << quint64(i.control) << quint64(i.words.size());
      for (auto word:i.words) stream << quint64(word);
    }
    if (stream.status()!=QDataStream::Ok) return false;
    *packet=std::move(data);
    return true;
  } catch (...) {
    return false;
  }
}
