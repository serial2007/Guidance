#pragma once

#define main appMain
#include "app/main.cpp"
#undef main

inline void createTestIndex(const QDir &dir, const QJsonArray &items) {
  MdStore::SaveBatch batch;
  auto lock = MdStore::tryIndexLock(dir);
  QString error;
  if (!lock || !batch.stageIndex(dir, items, {}, error) || !batch.commit(error))
    qFatal("create fixture: %s", qPrintable(error));
}
