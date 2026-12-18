# Guidance 文件格式

以下对应本仓库的 format 5。遇到不同版本，先按实际版本读源码。文中源码名相对于 Guidance 仓库根目录，安装后的技能可以独立使用。

## 定位与索引

`formatting.h` 的 `preferences()` 使用 Qt 用户级 INI。Windows 常见位置为 `%APPDATA%\Guidance\preferences.ini`，Linux 常见位置为 `~/.config/Guidance/preferences.ini`。以实际配置和用户指定路径为准。

| dataLocation | 数据根目录 |
| --- | --- |
| home 或默认 | 用户主目录下的 `.Guidance` |
| portable | 软件启动时的工作目录下的 `.Guidance` |
| custom | `customDataLocation` 指向的目录本身 |

`mdstore.cpp` 与 `main.cpp` 的 `loadItems`、`save` 规定索引和层级。示例展示一个一级词条和它的二级词条。

```json
{
  "format": 5,
  "items": [
    {"id":"f0","kind":"first","parent":"","title":"资料","file":"entries/资料.md","eol":"LF"},
    {"id":"s0","kind":"second","owner":"f0","parent":"","title":"专题","file":"entries/专题.md","eol":"LF"}
  ]
}
```

- ID 在当前索引内全局唯一，重命名、移动、升降级时保留原 ID，新增和复制的词条使用新 ID。更新前重新读索引。一级词条的父项只能是一级。二级词条必须有一级 `owner`，其父项为空或同一 owner 下的二级。不得成环。节点上限 100000，每条同类父链深度上限 64。保留原始顺序、`private`、`eol` 和未知字段。
- `file` 只能是 `entries/名称.md`，使用正斜杠，文件名不以点开头，忽略大小写后唯一。新建时同时检查索引和磁盘，避免覆盖未登记文件。标题可重复，改标题不必强行改文件名。不要跟随条目路径中的符号链接或目录联接。格式 4 是旧版 JSON 词条，不能只改版本号。
- 文本为 UTF-8，保留已有 BOM 和换行，单个索引、正文或缓存上限 64 MiB。程序使用文件版本校验和批量回滚。外部脚本也要防止与自动保存、坚果云等同步写入相冲突。`.rollback-*` 是各窗口的启动快照，勿当作工作目录。

## 正文与排版

词库正文在 `entries/名称.md`，排版缓存在 `entries/.rich/名称.html`。没有缓存时使用原生 Markdown。缓存有效时编辑器可直接显示缓存内的完整正文，因此修改文字、链接或状态时要让两份内容一致。只有颜色等表现变化时尽量保持 Markdown 字节完全不变。

1. 按 `MdStore::readEntry` 读取正文，移除 UTF-8 BOM。对代码之外的 Markdown 图片，将磁盘里的 `../assets/…` 按 `MdStore::assetPaths` 转为内部 `assets/…`。普通文件链接不做这项替换。`markdown.h` 将 `![图名|360x210](../assets/图.png)` 的末尾尺寸解析为显示宽高。图片和图注的居中另存为富文本段落对齐，勿将公式图当作插图调整。
2. 按 `RawCode::normalized` 将 CRLF、CR 转为 LF，保留末尾换行和其余空白。计算 UTF-8 字节的 SHA-256 小写十六进制。缓存首行严格为 `<!-- 哈希值 -->`，随后一个 LF。不要给过时的 HTML 换一个新哈希来掩盖正文差异。
3. 其余内容为 Qt 富文本 HTML，末尾紧接换行和 `<!--Guidance:BASE64-->`，结束标记后不加换行。解码为 UTF-8 JSON 数组。保留所有无关块、图片、公式、代码、字体和表格元数据。纯样式调整通常无需改尾注。
4. `document.h` 的 `RichDocument::read/write` 用 `block` 和 `text` 定位。后者为块文字加 `\n--images--`，再按顺序为每张图追加 `\x1f` 和图片名，整体按 UTF-8 求 SHA-1。块编号是 QTextDocument 的块序号，不能用 Markdown 行号或表格行号代替。改块文字后检查哈希与重复块匹配。
5. 独立文档使用同路径追加 `.html` 的侧车文件，例如 `笔记.md.html`。首行为 `<!-- Guidance file 原文件版本哈希 -->`，版本按原始文件字节算。不要把词库缓存头用于独立文件。

### 表格与任务状态

- 从 `editor.h` 的 `hitsTaskMarker` 和任务按钮逻辑核对当前版本。点击命中要求真实的文本列表块和非空 marker。普通方框字符、HTML 表单控件及 CSS 伪元素不能提供相同行为。
- 若原表已有任务单元格，保留该格的列表结构和缩进，仅同步相应的 `li` 类名 `unchecked` / `checked`、对应块的 `task` 值 1 / 2，以及正文中原有的任务表示。0 表示无标记。新建时优先沿用经验证的同版本样例，保持表格行列及其他单元格不变。表格 Markdown 不一定保留 Qt 列表语义，不能通过纯文本占位符推断交互成功。
- 未进行同版本回读时明确说明文件验证范围。用户禁止 GUI 时不要为验证启动应用或窗口探针。相关行为可查 `tests/probes/list-marker-product-probe.cpp`，普通列表测试不代表表格测试。

## 本地链接与原生 ZIP

- `Ctrl+K` 可插入网址、文件链接或日记本内已保存的公开页面。默认单击打开；启用「按住 Ctrl 单击打开超链接」后用 Ctrl 加单击。文内标题用 `#标题`。同一日记本内的页面和文档在当前窗口跳转。
- `filelink.h` 的 `encodeFileLink` 默认在同一挂载点（Windows 同一盘符）使用相对路径。文件链接开关为 `relativeFileLinks`，默认开启；页面和最近记录中的已保存目标独立优先使用相对路径。跨挂载点、跨盘或关闭文件相对路径时，文件链接写成 `file:///` URI。
- `main.cpp` 的 `documentLink` 以日记本根目录或独立文档所在目录为基准。例如从 `云盘/Documents/.Guidance` 链接到 `云盘/class/课程/第 1 章.pdf`，写 `../../class/课程/第%201%20章.pdf`。页面链接取索引 `file` 字段，例如 `entries/复习.md`；普通链接不套用图片的 `../assets/` 规则。
- 中文目录和文件名直接写 UTF-8 原文，不对整条路径调用 `quote()` 或 `as_uri()`。只转义会干扰解析的字符，例如文件名中的空格、`#`、`?`、`%` 分别写 `%20`、`%23`、`%3F`、`%25`，Markdown 目标中的括号可写 `%28`、`%29`。先分离查询和片段，不要转义 `#page=3` 中作为分隔符的 `#`。转换旧链接后核对解析结果与原目标一致。
- 只读脚本的 `--links` 核对常见行内 `file:///` 地址，跳过远程主机。相对路径、引用式链接、复杂转义、代码示例和特殊图片写法需要另按原文检查。含素材图片且签名无法确定时，核对 `mdstore.cpp` 的匹配规则再判断缓存是否过时。
- `entryarchive.cpp` 的原生 ZIP 根部为 `guidance.json`，包含 `format` 为 `Guidance-1`、`scope`、`roots` 和 `assets`。范围可为 `dictionary`、`first` 或 `second`，后两者只有一个根。每个节点保留 `title`、`body`、`rich`、`eol`、`bom`、`private`、`children` 和 `entries`。同类子项在 children，一级拥有的二级根在 entries。rich 不带磁盘哈希首行，body 使用内部素材路径。
- 仅按授权范围打包子树。收集正文、富文本及块元数据中引用的素材图片。assets 将 `assets/原名.png` 映射到小写 SHA-256，ZIP 成员是 `assets/哈希值`，同内容只写一次。无素材时为 `{}`。外部文件链接仍依赖原路径。验证清单、成员哈希、引用集合和私密范围，拒绝意外路径及链接。压缩整个词库目录不能代替原生导入包。
