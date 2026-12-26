#include "document/edit.h"
#include "storage/mdstore.h"
#include "storage/durability.h"

namespace document_io_probe {
static void require(bool ok, const char *message) {
  if (!ok) qFatal("document I/O: %s", message);
}
struct Trace {
  qint64 size, last = -1;
  int reports = 0;
  void operator()(qint64 done, qint64 total) {
    require(size == total && done > last && done <= total && (reports || !done), "progress bounds");
    last = done;
    ++reports;
  }
  bool complete() const { return last == size && reports >= 4; }
};

int run(int argc, char **argv) {
  QCoreApplication app(argc, argv);
  app.setApplicationName("Guidance-document-io-probe");
  QStandardPaths::setTestModeEnabled(true);
  QTemporaryDir temp;
  const QDir book(temp.path());
  require(temp.isValid() && book.mkpath("main"), "isolated notebook");
  const auto path = book.filePath("main/正文.md"), other = book.filePath("main/另一个.md");
  const auto value = QStringLiteral("汉字 𠮷  trailing  \r\n\r\nnext\n").repeated(36000);
  const auto version = SourceEdit::Edit::imported(value);
  const auto bytes = version.encode(QStringConverter::Utf8, true);
  require(bytes && bytes->bytes() == QByteArray("\xef\xbb\xbf") + value.toUtf8(), "encoded fixture");
  const auto &before = bytes->bytes();
  QString error;
  {
    MdStore::SaveBatch single;
    Trace output{before.size()}, checking{0};
    auto progress = [&](qint64 done, qint64 total) {
      output(done,total);
      require(QFileInfo::exists(path) == (done == total), "new file visible only when published");
    };
    require(single.stage(path,*bytes,error) && single.commit(error,progress,std::ref(checking)) &&
            output.complete() && !checking.reports, "standalone atomic create");
  }
  QByteArray data, revision;
  QString body, rich;
  bool bom = false;
  Trace read{before.size()}, entry{before.size()};
  require(MdStore::readBytes(path,data,std::ref(read)) && data == before && read.complete(), "read exact bytes");
  require(MdStore::readEntry(book,"main/正文.md",body,rich,bom,revision,std::ref(entry)) &&
          entry.complete() && body == value && rich.isEmpty() && bom && revision == MdStore::hash(before),
          "notebook read preserves BOM, Unicode and line endings");

  auto next = SourceEdit::Edit::imported("changed\n"+value);
  const auto after = next.text().toUtf8();
  {
    MdStore::SaveBatch batch;
    batch.setNotebook(book);
    QByteArray created;
    Trace input{before.size()}, output{after.size()+before.size()};
    bool checkedOld = false;
    auto progress = [&](qint64 done, qint64 total) {
      require(input.complete(), "write after baseline check");
      output(done,total);
      if (done > 0 && done < after.size() && !checkedOld) {
        require(MdStore::readBytes(path,data) && data == before, "partial replacement stays private");
        checkedOld = true;
      }
      if (done > after.size() && done < total)
        require(!QFileInfo::exists(other), "second document created atomically");
    };
    require(batch.stageEntry(book,"main/正文.md",next,false,revision,error) &&
            batch.stageEntry(book,"main/另一个.md",version,true,created,error) &&
            batch.stageAuxiliary(book.filePath("notes.bin"),QByteArray(400000,'x'),error) &&
            batch.commit(error,progress,std::ref(input)) && output.complete() && checkedOld,
            "only document bytes count in a multi-file transaction");
    require(MdStore::readBytes(path,data) && data == after && MdStore::readBytes(other,data) && data == before &&
            revision == MdStore::hash(after) && created == MdStore::hash(before), "committed byte identities");
  }
  {
    MdStore::SaveBatch unchanged;
    Trace output{0}, checking{before.size()};
    const auto old = MdStore::hash(before);
    require(unchanged.stage(other,*bytes,error,&old) && unchanged.commit(error,std::ref(output),std::ref(checking)) &&
            !output.reports && checking.complete(), "unchanged document checked without a write");
  }
  {
    MdStore::SaveBatch conflict;
    conflict.setNotebook(book);
    const auto occupied = book.filePath("main/occupied.md");
    Trace output{2*before.size()};
    auto race = [&](qint64 done, qint64 total) {
      output(done,total);
      if (done == 0) require(MdStore::writeBytes(occupied,"external"), "external writer");
    };
    require(conflict.stage(path,*bytes,error,&revision) && conflict.stage(occupied,*bytes,error) &&
            !conflict.commit(error,race) && output.last > 0 && output.last < output.size &&
            MdStore::readBytes(path,data) && data == after &&
            MdStore::readBytes(occupied,data) && data == "external", "rollback never signals successful completion");
  }
  {
    Trace changing{before.size()};
    auto grow = [&](qint64 done, qint64 total) {
      changing(done,total);
      if (changing.reports != 2) return;
      QFile out(other);
      require(out.open(QIODevice::Append) && out.write("x",1) == 1 && out.flush(), "grow during read");
    };
    require(!MdStore::readBytes(other,data,grow) && changing.last > 0 && changing.last < changing.size,
            "size change cannot report a complete read");
    const auto empty = book.filePath("main/empty.md");
    Trace zero{0};
    require(MdStore::writeBytes(empty,{}) && MdStore::readBytes(empty,data,std::ref(zero)) &&
            zero.reports == 1 && !zero.last && data.isEmpty(), "empty file");
  }
  return 0;
}
} // namespace document_io_probe
