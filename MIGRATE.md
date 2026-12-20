# 手动迁移到 2026122001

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
3. 将每个图鉴的 ID、标题、属性和按原顺序排列的词条写入本目录 `atlas.json`。保留 `private`、`readOnly`、`eol`。词条 `file` 从所属图鉴目录起算，用正斜杠；去掉 `kind` 和 `owner`。根词条 `parent` 为空。子词条放在父词条同名目录并明确登记。只自动识别图鉴根层的普通 Markdown，不递归扫描子目录，不跟随系统链接。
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
