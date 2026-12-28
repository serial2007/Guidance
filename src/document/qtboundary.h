#pragma once
// Retire the conversion entry points after Qt declares them. #undef alone
// cannot remove a C++ member. A lambda in the argument list keeps obj.f(),
// ptr->f() and Type::f() syntactically valid until the call-site assertion.
#include <QtWidgets>

// Qt wraps at physical font boundaries and repeats list indentation for
// each fragment. Only the structural writer may emit paragraph separators.
#undef toMarkdown
#define toMarkdown(...) toMarkdown([] { \
  static_assert(false, "Lossy Qt Markdown export: use Markdown::write"); \
  return QTextDocument::MarkdownDialectGitHub; \
}())

// The Qt importer loses empty items/cells and splits an image across its
// label's entities. Construct the document from Markdown events instead.
#undef setMarkdown
#define setMarkdown(...) setMarkdown([] { \
  static_assert(false, "Lossy Qt Markdown import: use Markdown::read"); \
  return QString(); \
}())

// A named entity is a text token, never an entire formatted fragment.
#undef fromMarkdown
#define fromMarkdown(...) fromMarkdown([] { \
  static_assert(false, "Qt fragment parser: use SourceFormat::cursorEntity or Markdown::read"); \
  return QString(); \
}())
