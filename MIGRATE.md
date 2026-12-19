# 手动迁移笔记本：9c92bed → 20261219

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

在「帮助 → 关于 Guidance」确认版本为 `20261219`。在仓库根目录运行 `python skills/guidance/scripts/check_library.py "笔记本目录"`，再用 `Guidance --cli list --notebook "笔记本目录"` 验证索引。打开副本核对层级、私密标记、公式、图片和排版，保存并重开。用其他 Markdown 阅读器核对相对图片路径。确认后再替换原目录、恢复同步，其他设备也要使用新版。
