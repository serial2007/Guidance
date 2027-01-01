<p align="center">
  <img src="resources/icons/breeze/kwrite.svg" width="72" alt="">
</p>
<h1 align="center">Guidance</h1>
<p align="center"><strong>面向超长文档优化的 Markdown 可视化编辑器</strong> · Linux / Windows</p>
<p align="center">基于 C++ 和 Qt 6 构建，用 Rocq 形式化验证编辑与写回规则。</p>
<p align="center">
  <a href="https://github.com/serial2007/Guidance/releases">下载</a> ·
  <a href="docs/guide.md">使用指南</a> ·
  <a href="docs/cli.md">命令行</a> ·
  <a href="docs/build.md">构建与打包</a>
</p>

![Guidance 中的摄影笔记，左侧是文件列表，右侧是带 LaTeX 公式、曝光参数表和链接的正文](resources/screenshot.png)

## 用 Guidance 写笔记

打开一个已有的 Markdown 文件或整个文件夹，就可以直接编辑。正文和源码共用同一份文件，按 `Ctrl+Alt+M` 在两者间切换。

- **超长文档优化**　长文自动启用分块排版时，优先计算可见区域的换行和行高，屏幕外的段落先估算高度，滚动到附近再精排。
- **写作**　在正文里编辑表格、图片和代码块。双击公式修改 LaTeX，分式可以在行内按全高显示。
- **注音与离线词典**　给中文标拼音、给日文标假名。选中生词，在段落下方查看日汉或英汉释义，查词结果不会写入正文。
- **整理**　用大纲浏览长文，跨文件搜索笔记，链接到另一篇文章的段落或 PDF 的某一页。也可以用日记本把笔记分成图鉴和词条。

笔记保存在本地。附加排版使用 HTML 和 CSS。只想看 Markdown 效果时，切换视图即可保留原有排版。

## 安装

在 [GitHub Releases](https://github.com/serial2007/Guidance/releases) 查看可用安装包。Arch Linux 用户也可以在仓库根目录执行以下命令，从当前源码构建并安装。

```sh
cd packaging/arch
makepkg -si
```

[其他平台与构建依赖](docs/build.md) · [旧版日记本迁移](MIGRATE.md) · [已知问题](KNOWN_ISSUES.md)

## 开发

Guidance 使用 MD4C 解析 Markdown。Rocq 证明覆盖部分编辑、定界符配对和原文写回规则。详见[核验方法](formal/README.md)和[证明缺口清单](formal/OPEN_OBLIGATIONS.md)。

项目采用 [MIT 许可证](LICENSE)。随附的词库、图标和第三方组件见[许可与署名](docs/credits.md)。
