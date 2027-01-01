[Guidance](../README.md) / 命令行

# 命令行

图形界面的「帮助 → 功能介绍与命令行…」和终端共用[命令清单](../src/cli/commands.cpp)。`Guidance --version` 查看软件版本，`Guidance --cli commands` 返回机器可读的命令、参数、示例和日记本格式版本 `formatVersion`。

```sh
Guidance --cli help
Guidance --cli help read
Guidance --cli notebooks
Guidance --cli read --standalone ./笔记.md
Guidance --cli lookup --text "急激に冷えてきたりしたら" --offset 8
```

`--standalone` 支持已有的 UTF-8 `.md`、`.markdown` 和 `.txt` 文件。若发现旧版配套 HTML，请查看 `htmlStatus` 和 `warning`。遇到 `disabled` 时先保留原件，核对正文和旧排版。

## AI 协作

让能运行本地命令的 AI 助手直接编辑 Guidance 窗口。无需复制整篇正文，也无需把未保存的修改先写回磁盘。可以把下面这段话连同资料交给助手。

> 用 Guidance CLI 找到正在编辑的章节，读一下最后两道题的格式。把附件里的新题追加到章末，保留 LaTeX 公式，用相对路径链接到 PDF 的对应页。写入后读回核对，切回原视图，留给我检查。

1. 用 `Guidance --cli windows` 确认目标窗口和文件，再用 `read --window 窗口ID` 取得当前内容、选区及版本。只读或有冲突时先处理文档状态。
2. 要插入 Markdown 标记，先用 `source --window 窗口ID` 切到源码，再读取窗口。向章末追加内容可用 `append --window 窗口ID --if-match 版本 --stdin`。版本不符时重新读取并核对差异。
3. 再次读取，核对追加位置、公式和链接。原来是正文视图时用 `render --window 窗口ID` 切回。需要保存时，用最新窗口版本执行 `save --window 窗口ID --if-match 版本`。

以上子命令均以 `Guidance --cli` 开头。窗口版本校验的是当前文档和 Markdown 内容。移动光标不会更改版本，用 `insert` 替换选区前还要核对位置与选中文字。

若助手直接编辑磁盘文件，窗口没有未保存的改动时，Guidance 会在检测到文件变化后重新加载。有未保存的内容时，优先通过窗口编辑，避免覆盖彼此的改动。

## 操作日记本

下面的命令会创建一个日记本和「课程」图鉴，再写入「第一章」。请确认 `./笔记` 是新路径，在同一目录中依次执行。

```sh
Guidance --cli init --notebook ./笔记
Guidance --cli create 课程 --notebook ./笔记
Guidance --cli create 第一章 --owner main/课程/README.md --text "# 复习计划" --notebook ./笔记
Guidance --cli list --notebook ./笔记
Guidance --cli read --path main/课程/第一章.md --notebook ./笔记
Guidance --cli search:context 复习 --notebook ./笔记
Guidance --cli check --notebook ./笔记
```

`--notebook` 接受日记本目录或 `notebook.json` 路径。`--file` 可用唯一标题或文件名定位。出现重名时，改用 `--path` 指定 `list` 返回的路径。查询结果可用 `--limit` 和 `--offset` 分页，`next` 为 `null` 时结束。磁盘版 `read` 的 `--start`、`--end` 指从 1 开始的行号，包含首尾两行。

常用查询还包括 `tasks --todo` 列出待办，`outline` 查看标题，`backlinks` 查反向链接，`unresolved` 找缺失的本地文件。用 `Guidance --cli help 命令名` 查看具体参数。

修改前先用 `read` 取得 `revision`，再把它传给 `--if-match`。`replace` 默认要求原片段只出现一次，`append` 和 `prepend` 不自动加换行。`write` 替换整个正文。内容可用 `--text`、`--stdin` 或 `--input` 指定。`batch` 在首个错误处停止，已完成的写入不会回滚。

## 连接正在编辑的窗口

```sh
Guidance --cli windows
Guidance --cli status --window 窗口ID
Guidance --cli read --window 窗口ID
```

把 `窗口ID` 换成 `windows` 返回的标识。`read --window` 包含未保存的 Markdown、当前选区和窗口版本。窗口选区按**当前视图**的 UTF-16 代码单元计数，从 0 开始，不含结束位置。要按源码偏移编辑，先用 `Guidance --cli source --window 窗口ID` 切到源码，再读取选区。

每条窗口请求最多 8 MiB。磁盘和窗口分别计算 `revision`，请勿混用。编辑窗口时用 `select` 和 `insert`，重新读取确认内容后再用 `save`，这些命令的 `--if-match` 应填写对应窗口的最新版本。访问私密内容需显式传入 `--private`，使用窗口命令时还要开启该窗口的私密视图。

在 Linux 上可直接从无桌面的终端使用离线命令。除帮助文本外，`--cli` 通常返回一行 UTF-8 JSON。脚本应检查 `ok`、`warning` 和退出码。`0` 表示成功，`1` 表示执行失败，`2` 表示参数错误，`3` 表示未找到，`4` 表示冲突、只读或窗口忙。
