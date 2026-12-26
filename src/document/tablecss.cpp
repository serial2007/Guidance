#include "document/tablecss.h"
#include "document/markdown.h"

namespace TableCss {
namespace {
QString px(double n) {
  return QString::number(n, 'f', QLocale::FloatingPointShortest) + "px";
}
QString rowSelector(int row) {
  return row ? QString("tbody > tr:nth-child(%1)").arg(row) : QStringLiteral("thead > tr");
}
QString cellSelector(int row, int column) {
  return rowSelector(row) + QString(" > :nth-child(%1)").arg(column + 1);
}
QString colorText(QColor color) {
  const auto rgba = color.name(QColor::HexArgb);
  return color.alpha() == 255 ? color.name() : color.name() + rgba.mid(1, 2);
}
QString sheet(QTextTable *table, const QString &id) {
  const auto format = table->format();
  const auto widths = Markdown::baseWidths(table);
  const int padding = Markdown::basePadding(table);
  QStringList root, rules;
  const auto scope = "#" + id + " + table";
  auto add = [&](const QString &selector, const QStringList &declarations) {
    if (!declarations.isEmpty())
      rules << scope + " " + selector + " { " + declarations.join("; ") + "; }";
  };
  if (format.hasProperty(QTextFormat::BlockAlignment)) {
    const auto align = format.alignment();
    root << (align.testFlag(Qt::AlignLeft) ? "margin-left: 0" : "margin-left: auto")
         << (align.testFlag(Qt::AlignRight) ? "margin-right: 0" : "margin-right: auto");
  }
  if (format.boolProperty(TableMeta::ContentFit))
    root << "width: fit-content";
  if (format.boolProperty(TableMeta::ExplicitPadding))
    add(":is(th, td)", {"padding: " + px(padding)});
  QStringList tracks;
  bool merged = false;
  for (int col = 0; col < table->columns(); ++col) {
    const int width = widths.value(col);
    tracks << (width ? px(width) : QStringLiteral("auto"));
    if (width)
      add(QString("tr > :nth-child(%1)").arg(col + 1), {"width: " + px(width)});
  }
  for (int row = 0; row < table->rows(); ++row) {
    if (const double extra = Markdown::rowExtra(table, row); extra > 0)
      add(rowSelector(row) + " > *", {"padding-block: " + px(padding + extra / 2)});
    for (int col = 0; col < table->columns(); ++col) {
      const auto cell = table->cellAt(row, col);
      if (cell.row() != row || cell.column() != col) {
        add(cellSelector(row, col), {"display: none"});
        continue;
      }
      QStringList props;
      if (cell.rowSpan() > 1 || cell.columnSpan() > 1) {
        merged = true;
        props << QString("grid-row: %1 / span %2").arg(row + 1).arg(cell.rowSpan())
              << QString("grid-column: %1 / span %2").arg(col + 1).arg(cell.columnSpan());
      }
      const auto background = cell.format().background();
      if (background.style() != Qt::NoBrush)
        props << "background-color: " + colorText(background.color());
      if (!props.isEmpty())
        add(cellSelector(row, col), props);
    }
  }
  if (merged) {
    root << "display: grid" << "grid-template-columns: " + tracks.join(' ');
    add(":is(thead, tbody, tr)", {"display: contents"});
  }
  if (!root.isEmpty())
    rules.prepend(scope + " { " + root.join("; ") + "; }");
  if (rules.isEmpty())
    return {};
  return "<style id=\"" + id + "\">\n" + rules.join('\n') + "\n</style>\n\n";
}

int pixels(QString value, int limit) {
  if (value == "0")
    return 0;
  if (!value.endsWith("px"))
    return -1;
  bool ok;
  const int n = value.chopped(2).toInt(&ok);
  return ok && n >= 0 && n <= limit ? n : -1;
}
int span(const QString &value) {
  bool ok;
  const int count = value.section("span ", -1).toInt(&ok);
  return ok && count > 0 ? count : 1;
}
}

bool sameLayout(QTextTable *a, QTextTable *b) {
  // Compare authored layout, never the screen widths after zoom or fit.
  return a->rows() == b->rows() && a->columns() == b->columns() &&
         sheet(a, {}) == sheet(b, {});
}

void insert(QString &markdown, const QList<QTextTable *> &tables) {
  const auto starts = SourceFormat::tableStarts(markdown);
  if (starts.size() != tables.size())
    return;
  for (int i = starts.size() - 1; i >= 0; --i) {
    const auto css = sheet(tables.at(i), "table-" + QString::number(i + 1));
    if (!css.isEmpty())
      markdown.insert(starts.at(i), css);
  }
}

Attachment attached(const QString &source, int table) {
  const Attachment none{table, {}, {}};
  int end = table;
  while (end && source.at(end-1).isSpace()) --end;
  if (end < 8 || QStringView(source).mid(end-8, 8).compare(u"</style>", Qt::CaseInsensitive)) return none;
  const int start = source.lastIndexOf("<style", end-8, Qt::CaseInsensitive);
  if (start < 0 || (start && source.at(start-1) != '\n')) return none;
  static const QRegularExpression tag(R"rx(^<style(?:\s+id=["']([A-Za-z_][\w-]*)["'])?\s*>)rx",
                                       QRegularExpression::CaseInsensitiveOption);
  const auto text = source.mid(start, end-start-8);
  const auto open = tag.match(text);
  if (!open.hasMatch()) return none;
  auto css = text.mid(open.capturedEnd()).trimmed();
  if (open.hasCaptured(1))
    css.replace("#" + open.captured(1) + " + table", "table");
  if (!css.startsWith("table ") && !css.startsWith("table{")) return none;
  return {start, open.captured(1), std::move(css)};
}

QHash<int, QString> extract(QString &markdown) {
  QHash<int, QString> result;
  if (!markdown.contains("<style", Qt::CaseInsensitive)) return result;
  const auto starts = SourceFormat::tableStarts(markdown);
  for (int i = starts.size()-1; i >= 0; --i) {
    const auto table = starts.at(i);
    auto style = attached(markdown, table);
    if (style.first == table) continue;
    result.insert(i, std::move(style.rules));
    markdown.remove(style.first, table-style.first);
  }
  return result;
}

// One drag owns only the adjacent stylesheet. Never export cell contents
// or enumerate remote table rows to change a column track or a row inset.
QString resize(const QString &before, int ordinal, QTextTable *table, int row) {
  const auto old = attached(before, int(before.size()));
  const auto id = before.isEmpty() ? "table-" + QString::number(ordinal+1) : old.id;
  const auto scope = id.isEmpty() ? QStringLiteral("table") : "#" + id + " + table";
  QString css = before;
  if (css.isEmpty()) css = "<style id=\"" + id + "\">\n</style>\n\n";
  auto set = [&](const QString &selector, const QString &key, const QString &value, bool add) {
    const auto name = scope + (selector.isEmpty() ? QString() : " " + selector);
    const QRegularExpression rule("(?<![\\w-])" + QRegularExpression::escape(name) + R"(\s*\{([^{}]*)\})");
    const QRegularExpression prop("(?:^|;)\\s*" + QRegularExpression::escape(key) + R"(\s*:\s*([^;]*))",
                                  QRegularExpression::CaseInsensitiveOption);
    qsizetype start = -1, count = 0;
    for (const auto &m : rule.globalMatch(css)) {
      for (const auto &p : prop.globalMatch(m.captured(1))) {
        start = m.capturedStart(1) + p.capturedStart(1);
        count = p.capturedLength(1);
      }
    }
    if (start >= 0) css.replace(start, count, value);
    else if (add) css.insert(css.lastIndexOf("</style>", -1, Qt::CaseInsensitive),
                             name + " { " + key + ": " + value + "; }\n");
  };
  if (row < 0) {
    const auto widths = Markdown::baseWidths(table);
    QStringList tracks;
    for (int i = 0; i < widths.size(); ++i) {
      tracks << px(widths.at(i));
      set(QString("tr > :nth-child(%1)").arg(i+1), "width", tracks.last(), true);
    }
    set({}, "width", "auto", false);
    set({}, "grid-template-columns", tracks.join(' '), false);
  } else {
    set(rowSelector(row) + " > *", "padding-block",
        px(Markdown::basePadding(table) + Markdown::rowExtra(table, row)/2), true);
  }
  return css;
}

void apply(QTextTable *table, const QString &css) {
  const int rows = table->rows(), columns = table->columns();
  QList<int> widths(columns, 0);
  int padding = TableMeta::DefaultPadding;
  bool explicitPadding = false, fit = false;
  Qt::Alignment alignment;
  QMap<int, double> rowPadding;
  struct Cell { int row, column, height, width; QColor background; };
  QList<Cell> cells;
  static const QRegularExpression rule(R"(([^{}]+)\{([^{}]*)\})");
  static const QRegularExpression column(R"(^tr > :nth-child\((\d+)\)$)");
  static const QRegularExpression cellRule(
      R"(^(?:thead > tr|tbody > tr:nth-child\((\d+)\)) > (?:\*|:nth-child\((\d+)\))$)");
  for (const auto &m : rule.globalMatch(css)) {
    const auto selector = m.captured(1).simplified();
    if (selector != "table" && !selector.startsWith("table "))
      continue;
    const auto target = selector.mid(5).trimmed();
    QHash<QString, QString> props;
    for (const auto &declaration : m.captured(2).split(';', Qt::SkipEmptyParts)) {
      const int colon = declaration.indexOf(':');
      if (colon > 0)
        props.insert(declaration.left(colon).trimmed().toLower(), declaration.mid(colon + 1).trimmed());
    }
    if (target.isEmpty()) {
      fit = props.value("width") == "fit-content";
      if (props.contains("margin-left") || props.contains("margin-right")) {
        const bool left = props.value("margin-left") == "auto", right = props.value("margin-right") == "auto";
        alignment = left ? (right ? Qt::AlignHCenter : Qt::AlignRight) : Qt::AlignLeft;
      }
    } else if (target == ":is(th, td)" || target == "tr > *") {
      const int pad = pixels(props.value("padding"), 60);
      if (pad >= 0) {
        padding = pad;
        explicitPadding = true;
      }
    } else if (const auto col = column.match(target); col.hasMatch()) {
      const int n = col.captured(1).toInt();
      const int w = pixels(props.value("width"), 4000);
      if (n >= 1 && n <= columns && w >= 0)
        widths[n - 1] = w;
    } else if (const auto cell = cellRule.match(target); cell.hasMatch()) {
      const int row = cell.captured(1).toInt();
      if (row < 0 || row >= rows)
        continue;
      if (!cell.hasCaptured(2)) {
        const auto pad = props.value("padding-block");
        if (!pad.endsWith("px"))
          continue;
        bool ok;
        const auto n = pad.chopped(2).toDouble(&ok);
        if (ok && n >= 0 && n <= 4156)
          rowPadding[row] = n;
        continue;
      }
      const int col = cell.captured(2).toInt();
      if (col < 1 || col > columns || props.value("display") == "none")
        continue;
      auto color = props.value("background-color");
      if (color.startsWith('#') && color.size() == 9)
        color = "#" + color.right(2) + color.mid(1, 6);
      cells.append({row, col - 1, span(props.value("grid-row")), span(props.value("grid-column")), QColor(color)});
    }
  }
  Markdown::layoutTable(table, widths, padding, explicitPadding);
  if (fit || alignment) {
    auto format = table->format();
    if (fit)
      format.setProperty(TableMeta::ContentFit, true);
    if (alignment)
      format.setAlignment(alignment);
    table->setFormat(format);
  }
  for (const auto &c : cells) {
    if (c.height > rows - c.row || c.width > columns - c.column)
      continue;
    if (c.height > 1 || c.width > 1)
      table->mergeCells(c.row, c.column, c.height, c.width);
    if (c.background.isValid()) {
      auto cell = table->cellAt(c.row, c.column);
      auto f = cell.format();
      f.setBackground(c.background);
      cell.setFormat(f);
    }
  }
  for (auto it = rowPadding.cbegin(); it != rowPadding.cend(); ++it)
    Markdown::setRowExtra(table, it.key(), qMax(0., 2 * (it.value() - padding)));
}
} // namespace TableCss
