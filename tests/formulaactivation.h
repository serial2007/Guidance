#pragma once
#include "tests/probe.h"
#include <QtTest/QTest>

// A cursor step and opening a formula are two distinct user actions.
// Use the actual displayed object for the double click, also in cells.
inline void passAndOpenFormula(QTextEdit *host, Qt::Key direction) {
  auto *page = dynamic_cast<WritingPage *>(host);
  if (!page || page->textCursor().hasSelection())
    qFatal("Expected a collapsed body caret");
  const int before = page->textCursor().position();
  const int pos = before - int(direction == Qt::Key_Left);
  auto c = page->textCursor();
  c.setPosition(pos);
  c.setPosition(pos+1, QTextCursor::KeepAnchor);
  if (!FormulaMeta::isFormula(c.charFormat()))
    qFatal("Missing adjacent formula");
  const int depth = page->history.snapshot().past.size();
  QTest::keyClick(page, direction);
  auto *input = page->findChild<QPlainTextEdit *>("formulaSource");
  if ((input && input->isVisible()) || page->textCursor().hasSelection() ||
      page->textCursor().position() != pos+int(direction == Qt::Key_Right) ||
      page->history.snapshot().past.size() != depth)
    qFatal("Horizontal movement must skip exactly one formula without opening or editing it");
  const auto frame = page->formulaFrame(pos, c.charFormat().toImageFormat());
  const auto visible = frame.intersected(page->viewport()->rect());
  if (visible.isEmpty()) qFatal("Formula outside test viewport");
  QTest::mouseDClick(page->viewport(), Qt::LeftButton, {}, visible.center().toPoint());
}
