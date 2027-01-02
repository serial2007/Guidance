#include "observe.h"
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
  for (auto b=doc.begin(); b.isValid(); b=b.next()) {
    out << b.position() << b.length() << b.text() << b.blockFormat() << b.charFormat();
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
Field read(std::uint32_t site,const QTextDocument *doc,const QString *wire) {
  Field field{current->instructions.size(),site,
              reinterpret_cast<std::uintptr_t>(doc ? static_cast<const void *>(doc) : wire),false,{}};
  if (bool(doc)==bool(wire)) return field;
  QDataStream out(&field.value,QIODevice::WriteOnly);
  out.setVersion(QDataStream::Qt_6_0);
  if (doc) document(out,*doc);
  else out << *wire;
  field.complete=out.status()==QDataStream::Ok;
  return field;
}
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
  });
}
extern "C" std::uint64_t guidance_observe_enter(std::uint32_t fn,std::uint32_t site,
                                        const QTextDocument *doc,const QString *wire) noexcept {
  std::uint64_t token=0;
  record([&]{
    current->calls.push_back({fn,current->instructions.size(),0,read(site,doc,wire),{},false});
    token=current->calls.size();
  });
  return token;
}
extern "C" void guidance_observe_exit(std::uint64_t token,std::uint32_t fn,std::uint32_t site,
                                       const QTextDocument *doc,const QString *wire) noexcept {
  record([&]{
    if (!token) return;
    auto &call=current->calls.at(token-1);
    if (call.function!=fn || call.returned) {current->interrupted=true;return;}
    call.exit=read(site,doc,wire);
    call.past=current->instructions.size();
    call.returned=true;
  });
}

extern "C" bool guidance_codec_entry(void *) asm(GUIDANCE_ABI_ROOT);
extern "C" int guidance_capture_codec(void *editor, Capture *result) noexcept {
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
    static constexpr char schema[]="GDC3" GUIDANCE_IMAGE_ID;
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
