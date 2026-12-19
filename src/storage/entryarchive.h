#pragma once
#include "app/tree.h"

namespace EntryArchive {
// A null source exports the dictionary. A null destination imports at the
// root of the corresponding column. Errors leave the existing trees intact.
bool write(const QString &file, const QDir &data, Tree *tree, Branch *branch,
           Item *source, bool includePrivate, QString &error);
bool read(const QString &file, const QDir &data, Tree *tree, Branch *branch,
          Item *destination, Item *&selected, QString &error);
} // namespace EntryArchive
