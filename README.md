<p align="center">
  <img src="resources/icons/breeze/kwrite.svg" width="72" alt="">
</p>
<h1 align="center">Guidance</h1>
<p align="center"><strong>为超长文档优化的 Markdown 可视化编辑器</strong></p>
<p align="center">C++17 · Qt 6 · <a href="formal/README.md">Rocq 形式化验证</a> · Linux / Windows</p>
<p align="center">
  <a href="https://github.com/serial2007/Guidance/releases">下载</a> ·
  <a href="docs/cli.md#ai-协作">AI 协作指南</a> ·
  <a href="docs/guide.md">使用指南</a> ·
  <a href="docs/cli.md">命令行</a> ·
  <a href="docs/build.md">安装与构建</a>
</p>

## AI 协作与文档热更新

> 把这份 PDF 里的习题补到我正在看的章节末尾，保留公式，给每道题加上原文页码链接。

**AI 协作**　Codex 等能运行本地命令的 AI 助手可通过 [Guidance CLI](docs/cli.md#ai-协作) 读取当前窗口的正文和选区，直接在文档里修改。改动在原窗口可见，也可以撤销。

**文档热更新**　外部工具改写文件后，Guidance 会自动刷新已打开的文档。若窗口里还有未保存的编辑，Guidance 会保留本地内容并提示冲突。

![Guidance 编辑摄影笔记，正文包含 LaTeX 公式、曝光参数表和链接](resources/screenshot.png)

## 软件功能

| 功能 | 简介 |
| --- | --- |
| 可视化编辑 | 在排版正文、Markdown 视图和源码之间切换，编辑同一份文件。 |
| 超长文档 | 按需分块排版，优先计算可见区域的换行和行高。 |
| 文字排版 | 分别设置中英文字体，调整字号、行距和对齐，支持标题、引用与任务列表。 |
| 公式与代码 | 编辑行内和行间 LaTeX 公式，支持代码高亮、自动换行和块内横向滚动。 |
| 表格与图片 | 编辑表格行列和对齐方式，调整图片尺寸、旋转角度与替代文字。 |
| 复制与粘贴 | 可保留网页格式、按 Markdown 解析或只粘贴纯文本。 |
| 注音与词典 | 为中文标拼音、为日文标假名，离线查询日汉和英汉释义。 |
| 文件与日记本 | 打开单篇文档或文件夹，用图鉴和词条分层整理笔记、挂载外部目录。 |
| 搜索与导航 | 跨文件搜索，沿大纲或链接跳转到标题、段落和 PDF 页码。 |
| 保存与恢复 | 支持自动保存、历史版本、只读模式和文件冲突处理。 |
| 导入与导出 | 导入网页和 EPUB，导出 Markdown、HTML、PDF、ODT、EPUB 等格式。 |
| 命令行 | 用脚本检索、批量编辑笔记，或连接正在编辑的窗口。 |

[MIT 许可证](LICENSE) · [第三方署名](docs/credits.md)
