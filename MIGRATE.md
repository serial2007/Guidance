# 单文件正文

新保存的词条和独立文件把 Markdown、行内 CSS 和表格样式表放在同一文件中。公式默认继承所在段落的字号。仍可读取历史公式和表格排版注释，打开、浏览、切换视图不会迁移文件。正文没有版本头。`notebook.json` 和 `atlas.json` 继续记录索引版本。

迁移旧文件前，先在同步目录外备份正文、配套 HTML 和索引。只处理签名与原始字节匹配的文件。以 Markdown 为准，核对文字、链接、公式、图片尺寸、图注和任务状态。用 `Guidance --cli write --standalone ./笔记.md --html-input ./笔记.md.html --input ./笔记.md --if-match 正文版本 --if-html-match 排版版本` 可显式导入匹配的旧排版，版本取自 `read`。不能确认内容一致时保留原件。查看和切换模式不执行迁移。

# 在电脑之间移动日记本

便携导出支持 `20261221` 和 `2026122001` 两种索引版本，日记本和挂载图鉴可以使用不同版本。导出副本使用当前版本，原文件保持不变。先保存所有编辑，暂停同步。使用下列命令在已存在的父目录下创建新目录，也可以指定空目录。

```sh
Guidance --cli portable "./移动副本" --notebook "./日记本" --private
Guidance --cli list --notebook "./移动副本" --private
Guidance --cli check --notebook "./移动副本" --private
```

去掉 `--private` 会排除私密图鉴、私密词条及其后代。副本中的挂载图鉴已经移入 `main/`，同名目录自动加序号，保留 ID、父子关系、顺序和只读标记。工具会校验并合入旧版排版，复制已登记的正文及其引用的图鉴内图片与附件，重新计算 Markdown 和行内 HTML 的相对链接。校验完再发布整个目录。源文件变化、排版失效、引用的 `assets/` 文件缺失或目标非空时会中止。

输出中的 `externalLinks` 是未纳入副本的本地链接出现次数，包含排版中的引用。同一资源可能出现多次。如果该值非零，请在迁移前用 `Guidance --cli links 词条ID --notebook "./移动副本" --private` 核对目标。图鉴外的本机文件只保留指向原位置的链接，换机时需自行搬移，或者先放入图鉴目录并更新引用。未引用的杂项文件、未登记的嵌套笔记、系统链接、历史版本和本机缓存不会随副本搬移。把副本整个目录复制到新机器，检查图鉴层级、图片和 PDF 页码，确认后再处理旧目录。

# 历史格式迁移到 2026122001（仅用于旧版双文件程序）

程序不自动迁移旧目录。先关闭使用该日记本或外部文件的窗口，暂停同步，把日记本和外部目录备份到同步目录之外。先在副本上操作。更早的 `format: 5` 数据先按下方历史步骤整理正文和排版。

一个图鉴对应一个目录。`notebook.json` 只保存有序的目录引用和父图鉴 ID。`directory` 和 `mount` 二选一。子图鉴的层级由 `parent` 表示，和磁盘目录的包含关系无关。

```json
{
  "version":"2026122001",
  "atlases":[
    {"directory":"main/书架","parent":""},
    {"mount":"../物理","parent":"a"}
  ]
}
```

`main/书架/README.md` 是书架首页，`main/书架/atlas.json` 保存 `{"version":"2026122001","id":"a","title":"书架","items":[]}`。外部图鉴以 `../物理/` 本身为根，首页是 `../物理/README.md`。其 `atlas.json` 例如：

```json
{
  "version":"2026122001","id":"b","title":"物理","readOnly":true,
  "items":[
    {"id":"c","parent":"","title":"第一章","file":"第一章.md"},
    {"id":"d","parent":"c","title":"第一节","file":"第一章/第一节.md"}
  ]
}
```

1. 持有 `notebook.json`、涉及的 `atlas.json`、原文件和目标文件的写锁，按 `src/storage/appcache.h` 的规则取锁。遇到占用、重名异内容、版本变化或不明文件就停止。保留初始字节和路径映射。
2. 从旧 `items` 按 `kind`、`owner`、`parent` 拆分图鉴。将原 `entries/` 或 `main/标题.md` 的图鉴正文放入图鉴目录的 `README.md`，把所属词条和图片移到同一目录。原来逐页挂载时，先核对实际文件和本地副本，去掉外部多余的 `sub/` 层和逐页 `mount`。不覆盖已有首页或元数据。
3. 将每个图鉴的 ID、标题、属性和按原顺序排列的词条写入本目录 `atlas.json`。保留 `private`、`readOnly`、`eol`。词条 `file` 从所属图鉴目录起算，用正斜杠；去掉 `kind` 和 `owner`。根词条 `parent` 为空。子词条放在父词条同名目录并明确登记。自动识别图鉴根层支持的 Markdown、纯文本、日志和 README 文件，不递归扫描子目录，不跟随系统链接。
4. 移动正文时一起移动 `.md.html` 和对应 `assets/`。按原版本的链接基准先定位旧目标，再按映射从新正文目录重算相对链接，保留查询、页码、锚点和转义。同步改有效 HTML 的链接，保留尾注、正文 BOM 和换行。先验证旧签名；只对同步更新的有效排版生成 `<!-- Guidance file version="2026122001" sha256="新正文原始字节的 SHA-256 小写十六进制" -->` 首行，末尾一个 LF。损坏的排版单独保留。
5. 复核版本，依次原子发布附件、正文与排版、图鉴元数据，最后发布 `notebook.json`。失败时仅还原本次写入且未被再次修改的文件。用 `Guidance --cli list --notebook 目录`、`check --root 图鉴ID`、`unresolved --root 图鉴ID` 和 `locate ID` 核对原 ID、层级、目标、私密、只读和相对链接，再归档旧文件并释放锁。各命令都指定同一 `--notebook 目录`。

---

## 历史步骤 9c92bed → 20261219

适用于上一版根目录索引含 `"format": 5` 的笔记本。新版不自动迁移。先关闭所有窗口，暂停同步，把整个笔记本复制到同步目录之外。先在副本上操作，每本分别处理。

```text
notebook.json
entries/
  示例.md
  示例.md.html
  assets/
    图.png
```

1. 将根目录的 `assets/` 移到 `entries/assets/`。若目标已存在，逐文件比对后合并，遇到同名异内容先停下。保留其他资料目录。
2. 在 `entries/*.md` 中，将实际图片的 `![图](../assets/图.png)` 改为 `![图](assets/图.png)`。保留图名、尺寸、转义、BOM 和换行。不要全局替换代码示例、普通链接或 `entries/` 开头的页面链接。独立文档的图片位置不变。
3. 将 `entries/.rich/示例.html` 移到 `entries/示例.md.html`。没有排版文件的词条不必创建。旧首行中的 SHA-256 应等于第 2 步之后的 Markdown 去掉 UTF-8 BOM、换行统一为 LF 后的哈希。不匹配说明排版已过期，先单独保留，不能直接换签名。
4. 对匹配的排版文件，只把首行改成 `<!-- Guidance file version="20261219" sha256="哈希值" -->`，行尾用 LF。这里的哈希值是**最终 Markdown 原始文件字节**的 SHA-256 小写十六进制，包含 BOM 和原换行。在 Linux 用 `sha256sum "entries/示例.md"`，在 PowerShell 用 `(Get-FileHash "entries/示例.md" -Algorithm SHA256).Hash.ToLowerInvariant()`。保留后面的 HTML 和 `<!--Guidance:…-->` 尾注，尾注后不加换行。独立文件的 `.md.html`、`.txt.html` 等不用移动；核对旧首行 `<!-- Guidance file 哈希值 -->` 与正文原始字节匹配后，沿用该哈希值改成新首行。
5. 把根目录旧索引的 `"format": 5` 替换成 `"version": "20261219"`，文件改名为 `notebook.json`。保留 `items` 的顺序、所有字段和 ID，`file` 仍是 `entries/示例.md`。
6. 确认公式源码和排版尾注完整后，可移除 `assets` 中仅用于公式渲染的 `formula-svg-*.svg`、`formula-m-*.png`、`formula-t-*.png`。保留正文直接引用的图片和附件。旧排版中的公式图片名属于块指纹的一部分，手工迁移时保留它，应用会从源码重绘。将可能含有独立修改的 `.rollback-*` 和历史备份移出同步目录，确认 `.rich` 为空后删除空目录。

以下验证仅适用于当时的 `20261219` 版本。在仓库根目录运行 `python skills/guidance/scripts/check_library.py "笔记本目录"`，再用 `Guidance --cli list --notebook "笔记本目录"` 验证索引。打开副本核对层级、私密标记、公式、图片和排版，保存并重开。用其他 Markdown 阅读器核对相对图片路径。确认后再替换原目录、恢复同步，其他设备也要使用新版。
