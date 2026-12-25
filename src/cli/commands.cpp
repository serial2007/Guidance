#include "cli/commands.h"
#include "storage/mdstore.h"
#include <QtWidgets>

namespace Cli {
namespace {
const QString page = "root offset limit";
const QString edit = "text stdin input if-match";
const QString input = "text stdin input";
const QString targets = "parent owner top";
const QString search = "exact case-sensitive";
const QString usageNotes = QStringLiteral(
    "目标：直接传入正文路径，或用 --file 唯一标题或文件名、--path 相对或绝对路径。\n"
    "范围：--notebook 目录或索引路径，默认上次使用的笔记本。--root 路径 包含该词条及子树。\n"
    "分页：--offset 从 0 开始，--limit 默认 100；用 next 继续，null 表示结束。行号从 1 开始。\n"
    "正文：--text 文本、--stdin、--input UTF-8文件 三选一；--if-match 使用 read 返回的 revision。\n"
    "排版随正文保存。htmlStatus 为 disabled 表示旧版 HTML 异常，已停用旧排版和自动保存。\n"
    "层级：--parent 同栏父项，--owner 词条所属图鉴，--top 图鉴根目录。\n"
    "私密：默认排除私密词条和后代。--private 显式包含；窗口还须已开启私密视图。\n"
    "结果：一行 UTF-8 JSON。退出码 0 成功，1 操作失败，2 参数错误，3 未找到，4 冲突或只读。");
}

const QList<Command> &commands() {
  static const QList<Command> all{
    {"通用","help","","","查看全部命令或指定命令的用法","help read"},
    {"通用","--version","","","输出软件版本；Guidance --version 只输出数字","--version"},
    {"通用","commands","","","列出机器可读的命令、参数、作用范围和示例","commands"},
    {"通用","lookup","",input+" offset","离线查词。默认查所选全文；--offset 按 UTF-16 光标位置查词，从 0 开始，左侧优先。","lookup --text 急激に冷えてきたりしたら --offset 8"},
    {"通用","notebooks","","","列出默认和最近的笔记本及可用状态","notebooks"},
    {"通用","windows","","private","列出运行中的窗口及当前文件","windows"},
    {"通用","batch","",input+" notebook private","依次运行 JSON 参数数组，首个错误处停止。已完成的命令保留。","batch --text '[[\"info\"],[\"list\",\"--limit\",\"5\"]]'"},
    {"笔记本","info","","","查看笔记本位置、版本、词条数和正文大小","info"},
    {"笔记本","init","","","在指定目录新建笔记本","init --notebook ./笔记"},
    {"笔记本","list","",page,"按目录层级列出词条和路径","list --limit 20"},
    {"笔记本","locate","路径","standalone","定位正文、旧配套文件、图片目录和词条层级；独立文件用 --standalone 路径","locate --file 读书笔记"},
    {"笔记本","check","",page,"检查缺失正文、排版签名和图片引用，按问题分页","check"},
    {"笔记本","portable","目录","","将已保存的笔记本、挂载图鉴及引用的资源导出到空目录，--private 包含私密词条","portable ./副本"},
    {"笔记本","index","","rebuild clear-private","增量更新本机全文索引，--rebuild 重建，--private 包含私密词条，--clear-private 清除私密索引","index --rebuild"},
    {"查询","history","路径","","列出本机保留的历史版本，最新的在前","history --file 日记"},
    {"编辑","restore","路径 版本","if-match","从历史还原正文和样式，版本取自 history 的 id","restore --file 日记 版本"},
    {"笔记本","export","文件","","导出 ZIP；导出 EPUB 时用 --root 指定图鉴","export 笔记.zip"},
    {"查询","read","路径","start end html standalone","读取 Markdown 和版本，可按起止行截取（含首尾）。--html 读取旧版配套 HTML 原文；--standalone 路径读取独立文件","read --path main/读书笔记/README.md --start 1 --end 20"},
    {"查询","search","关键词",page+" titles words "+search,"--words 使用分词匹配；查标题和正文，返回片段与行号；--titles 只查标题，--exact 关闭简繁通用","search 复习 --limit 10"},
    {"查询","search:context","关键词",page+" words "+search,"逐行查正文，返回文件、行号和行文本","search:context 复习"},
    {"查询","outline","路径","offset limit","提取 Markdown 标题、层级和行号","outline --file 读书笔记"},
    {"查询","wordcount","路径","","统计源码的行数、字数、字符数和字节数","wordcount --file 读书笔记"},
    {"查询","tasks","",page+" done todo","列出任务、行号和正文版本；可筛选完成状态","tasks --todo"},
    {"查询","tags","",page,"统计 Markdown 中的 #标签 和出现次数","tags"},
    {"查询","links","路径","offset limit","解析正文中的页面、文件、图片和外部链接","links --file 读书笔记"},
    {"查询","backlinks","路径",page,"找出链接到指定词条的来源和行号","backlinks --file 读书笔记"},
    {"查询","unresolved","",page,"查找目标不存在的本地链接和图片","unresolved"},
    {"查询","assets","",page,"列出正文引用的图片、实际位置和来源行","assets"},
    {"编辑","create","标题",targets+" secret mount mkdir "+input,"默认新建图鉴，--owner 图鉴首页路径 新建词条；--mount 目录 直接关联目录内的 README.md 和 assets/guidance，只识别本层未登记的 Markdown；--secret 与 --private 同用","create 读书笔记 --text \"# 书单\""},
    {"编辑","mount","路径 目标目录","mkdir","把没有词条的图鉴移入目录，首页为 README.md。已有图鉴用 create 标题 --mount 目录 关联。--mkdir 新建目录","mount 图鉴首页路径 ../资料"},
    {"编辑","move-folder","路径 目录","","将整个图鉴移入指定目录，合并已有文件。冲突时移入文件改名，首页优先保留移入版本的原名","move-folder 图鉴首页路径 ../资料"},
    {"编辑","restore-folder","路径","","将挂载的整个图鉴文件夹移回日记本的 main 目录","restore-folder 图鉴首页路径"},
    {"编辑","unmount","路径","","解除图鉴挂载，保留外部目录和文件","unmount 图鉴首页路径"},
    {"编辑","write","路径",edit+" html html-input if-html-match raw standalone","正文和样式写入同一文件。--html 或 --html-input 文件 导入旧排版。--raw 仅更新正文。独立文件用 --standalone 路径","write --file 读书笔记 --input 草稿.md"},
    {"编辑","append","路径",edit,"在正文末尾追加，不自动换行","append --file 读书笔记 --stdin"},
    {"编辑","prepend","路径",edit,"在正文开头插入，不自动换行","prepend --file 读书笔记 --stdin"},
    {"编辑","replace","路径 原文",edit+" all","精确替换唯一片段；--all 替换全部","replace --file 读书笔记 书单 --text 阅读计划"},
    {"编辑","task","路径","line done todo toggle if-match","按行完成、取消或反转一个 Markdown 任务","task --file 读书笔记 --line 3 --done"},
    {"编辑","rename","路径 新标题","if-match","修改标题并重命名正文和排版文件","rename --file 读书笔记 阅读计划"},
    {"编辑","move","路径",targets+" if-match","移动到同栏父项、图鉴根目录或另一图鉴","move --file 读书笔记 --top"},
    {"编辑","copy","路径 新标题",targets+" if-match","复制单个词条及排版，默认放在原词条旁","copy --file 读书笔记 阅读副本"},
    {"编辑","delete","路径","if-match recursive","删除正文和排版。含子项时须指定 --recursive，图片保留","delete --file 阅读副本"},
    {"窗口","status","","","查看当前窗口、文件路径和未保存状态","status --window 窗口ID"},
    {"窗口","open","路径","anchor","在指定窗口打开词条，可跳到锚点","open 词条路径 --anchor 书单 --window 窗口ID"},
    {"窗口","read","","","读取未保存正文、窗口版本和选区，位置按当前视图的 UTF-16 计","read --window 窗口ID"},
    {"窗口","find","文本",search,"查找并选中下一处文本","find 书单 --window 窗口ID"},
    {"窗口","select","","start end if-match","设置光标或选区，偏移从 0 开始，结束位置不含在内","select --start 0 --end 2 --window 窗口ID"},
    {"窗口","source","","","切到 Markdown 源码","source --window 窗口ID"},
    {"窗口","render","","","切到图文排版","render --window 窗口ID"},
    {"窗口","insert","",edit,"在光标处插入或替换选区","insert --text 新内容 --window 窗口ID"},
    {"窗口","append","",edit,"在当前文档末尾追加","append --stdin --window 窗口ID"},
    {"窗口","actions","","","列出可调用的编辑和排版操作及其状态","actions --window 窗口ID"},
    {"窗口","action","操作","if-match","执行 actions 返回的操作，例如对选区加粗","action 加粗 --window 窗口ID"},
    {"窗口","undo","","if-match","撤销上一步编辑","undo --window 窗口ID"},
    {"窗口","redo","","if-match","重做上一步编辑","redo --window 窗口ID"},
    {"窗口","save","","if-match all","保存当前界面，--all 保存本窗口全部词条","save --window 窗口ID"},
    {"窗口","save-all","","if-match","保存本窗口全部词条","save-all --window 窗口ID"}
  };
  return all;
}

QStringList Command::flags() const {
  QStringList keys = options.split(' ', Qt::SkipEmptyParts);
  if (window())
    keys << "window" << "private";
  if (book()) {
    keys << "notebook";
    if (name != "init")
      keys << "private";
    if (name == "export")
      keys << "root";
  }
  if (target())
    keys << "file" << "path";
  return keys;
}

QString Command::usage() const {
  QString text = name;
  if (!arguments.isEmpty())
    text += " " + arguments;
  if (name == "help")
    text += " [命令]";
  if (window())
    text += " --window 窗口ID";
  if (name == "init")
    text += " --notebook 目录";
  return text;
}

QString helpText(const QString &name) {
  QString result, group;
  for (const auto &cmd : commands()) {
    if (!name.isEmpty() && cmd.name != name)
      continue;
    if (group != cmd.group) {
      group = cmd.group;
      result += "\n" + group + "\n";
    }
    result += "  " + cmd.usage().leftJustified(25) + "  " + cmd.description + "\n";
    if (!name.isEmpty()) {
      if (!cmd.flags().isEmpty())
        result += "  参数：--" + cmd.flags().join(" --") + "\n";
      result += "  示例：Guidance --cli " + cmd.example + "\n";
    }
  }
  if (result.isEmpty())
    return {};
  return "Guidance --cli 命令 [参数] [选项]    查看示例：Guidance --cli help 命令\n" +
         result + "\n" + usageNotes + "\n";
}

QJsonObject capabilities() {
  QJsonArray items;
  for (const auto &cmd : commands())
    items.append(QJsonObject{{"name",cmd.name},{"group",cmd.group},{"usage",cmd.usage()},
                             {"scope",cmd.window() ? "window" : cmd.book() ? "notebook" : "global"},
                             {"options", QJsonArray::fromStringList(cmd.flags())},
                             {"description",cmd.description},{"example","Guidance --cli " + cmd.example}});
  return {{"version",GUIDANCE_VERSION},{"formatVersion",MdStore::Version},{"commands",items},{"notes",usageNotes}};
}

void showGuide(QWidget *parent) {
  QDialog dialog(parent);
  dialog.setWindowTitle("功能介绍与命令行");
  dialog.resize(780, 535);
  auto *layout = new QVBoxLayout(&dialog);
  auto *query = new QLineEdit;
  query->setPlaceholderText("搜索命令或功能，例如：定位、任务、链接、排版…");
  query->setClearButtonEnabled(true);
  layout->addWidget(query);
  auto *split = new QSplitter;
  layout->addWidget(split, 1);
  auto *tree = new QTreeWidget;
  tree->setHeaderHidden(true);
  auto *details = new QTextBrowser;
  split->addWidget(tree);
  split->addWidget(details);
  split->setStretchFactor(1, 1);
  auto *buttons = new QDialogButtonBox;
  auto *copy = buttons->addButton("复制示例", QDialogButtonBox::ActionRole);
  auto *close = buttons->addButton("关闭", QDialogButtonBox::RejectRole);
  layout->addWidget(buttons);
  QObject::connect(close, &QPushButton::clicked, &dialog, &QDialog::accept);
  QTreeWidgetItem *group = nullptr;
  for (const auto &cmd : commands()) {
    if (!group || group->text(0) != cmd.group) {
      group = new QTreeWidgetItem(tree, {cmd.group});
      group->setFlags(group->flags() & ~Qt::ItemIsSelectable);
    }
    auto *item = new QTreeWidgetItem(group, {cmd.name});
    item->setToolTip(0, cmd.description);
    item->setData(0, Qt::UserRole, int(&cmd - commands().constData()));
  }
  tree->expandAll();
  QObject::connect(tree, &QTreeWidget::currentItemChanged, &dialog, [=](QTreeWidgetItem *item) {
    copy->setEnabled(item && item->parent());
    if (!item || !item->parent()) {
      details->setPlainText("没有匹配的命令。");
      return;
    }
    const auto &cmd = commands().at(item->data(0, Qt::UserRole).toInt());
    copy->setProperty("example", "Guidance --cli " + cmd.example);
    details->setHtml("<h2>" + cmd.name + "</h2><p>" + cmd.description.toHtmlEscaped() +
        "</p><h3>用法</h3><p><code>Guidance --cli " + cmd.usage().toHtmlEscaped() +
        "</code></p>" + (cmd.flags().isEmpty() ? QString() : "<p>--" + cmd.flags().join(" &nbsp; --") + "</p>") +
        "<h3>示例</h3><p><code>Guidance --cli " + cmd.example.toHtmlEscaped() +
        "</code></p><hr><p>" + usageNotes.toHtmlEscaped().replace('\n', "<br><br>") + "</p>");
  });
  QObject::connect(copy, &QPushButton::clicked, &dialog, [copy] {
    QApplication::clipboard()->setText(copy->property("example").toString());
  });
  QObject::connect(query, &QLineEdit::textChanged, &dialog, [tree](const QString &word) {
    QTreeWidgetItem *first = nullptr;
    for (int i = 0; i < tree->topLevelItemCount(); ++i) {
      auto *group = tree->topLevelItem(i);
      bool any = false;
      for (int j = 0; j < group->childCount(); ++j) {
        auto *item = group->child(j);
        const auto &cmd = commands().at(item->data(0, Qt::UserRole).toInt());
        const bool show = (cmd.group + cmd.usage() + cmd.description + cmd.example +
                           " --" + cmd.flags().join(" --")).contains(word.trimmed(), Qt::CaseInsensitive);
        item->setHidden(!show);
        if (show && !first)
          first = item;
        any |= show;
      }
      group->setHidden(!any);
    }
    tree->expandAll();
    tree->setCurrentItem(first);
  });
  tree->setCurrentItem(tree->topLevelItem(0)->child(0));
  query->setFocus();
  dialog.exec();
}
} // namespace Cli
