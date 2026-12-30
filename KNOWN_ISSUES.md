# Guidance 2027-11 剩余问题与历史核实清单

本次归档对应 [`b04972a`](https://github.com/serial2007/Guidance/commit/b04972a1c1e4b200d16e50bda9f4d5c17df7f39b)。在 Linux x86_64、Qt 6.12.1 下完成 260 项 CTest 和 177 个 Rocq 模块核验。显示测量使用 Qt 离屏窗口。

## 仍需留意的显示差异

### 注音在高倍率重开后的细微水平差异

显示比例 165%、文档缩放 208% 时重开，点击注音并进入原位编辑。普通和分窗模式共 472 次可见点击，其中 6 次字形墨迹的水平重心差超过 0.25 物理像素，最大 0.2539。垂直差最大 0.0474。另有 8 个位置在视口外，未计入。常规启动的六个显示比例共 2,880 次均低于 0.25。此项记录的是墨迹重心，不表明整行移动了一个像素。

### 含代码的长文缩放耗时

使用 [等长缩放基准](tests/zoom_benchmark.py) 的三轮交错手势，每种显示比例下各 144 帧代码与相同数量的等长正文对照。按手势到有效首帧绘制的总耗时计算，比值超过 2 记为超限。首次访问新字号与重复访问的差异单列。该计时不含物理设备和桌面合成器的延迟。

| 位置 | 显示比例 | 总耗时比 | 首次字号 | 已访问字号 | 结果 |
| --- | ---: | ---: | ---: | ---: | --- |
| 原文 094 | 125% | 2.3805 | 2.8551 | 1.7866 | 超限 |
| 原文 094 | 165% | 2.3868 | 2.8491 | 1.8933 | 超限 |
| 094 标题 | 125% | 1.4356 | 1.5963 | 1.2585 | 达标 |
| 094 标题 | 165% | 2.3671 | 2.3504 | 2.3832 | 超限 |
| 合成长文 | 125% | 2.3949 | 3.1504 | 1.7111 | 超限 |
| 合成长文 | 165% | 1.9186 | 2.3699 | 1.5075 | 达标 |

本轮共 1,728 次有效手势，六组中两组达标，单帧最长 18.705 毫秒。历史测量存在一定波动。2027-10 的原文 094 在 125% 下测得 2.0073 倍，超过阈值约 1.572 毫秒。不要将某一轮的平均值解释成每帧的承诺。

## 供维护者逐项核实的历史记录

基准为 [2027-10](https://github.com/serial2007/Guidance/commit/4b357102febabd00d77f3b97843d64ef11b9fa81)。以下是复查线索，并非 164 个已经确认且尚未修复的缺陷。65 份留存 CTest 日志中有 105 条失败记录、42 个不同的测试名，另参考独立操作回放和计时。相同入口在不同显示比例失败不重复计数。历史日志并不完整。

优先核实项的函数范围与相应修复提交有交集。关联项只表示涉及相同的调用路径、相邻规则或后续替代实现，缺少足以定位根因的独立证据。代码链接固定到当时版本。是否需要增加新的逐函数证明由维护者核实决定。当前的表格恢复证明已随功能提交，详见 [形式化核验说明](formal/README.md)。

### 优先核实（59）

| 序号 | 生产函数 | 历史现象 | 核对入口 |
| ---: | --- | --- | --- |
| 1 | [`CodeScroll::project`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/codescroll.cpp#L578-L696) | 代码行高、网格、行号及横滚条错位 | `code-layout-probe`、`windowed-code-layout`、`code-shading-1.25`、`code-shading-1.5`、`code-shading-1.75`、`code-shading-2` |
| 2 | [`EditHistory::closedRun`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/undohistory.h#L203-L230) | 嵌套列表和松散列表重做丢失结构 | `code-layout-probe` |
| 3 | [`Editor::changeBlockStyle`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L4669-L4737) | 退出代码后丢混合字体 | `inline-exit-probe` |
| 4 | [`Editor::finishFenceWidths`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L307-L336) | 围栏增宽与末行段落先后、退出回缩及撤销 | `code-layout-probe` |
| 5 | [`Editor::finishFormula`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L5120-L5238) | 公式浮窗定位、选中及大小；公式单元格历史与基线 | `formula-dialog-zoom-probe`、`inline-formula-align-probe`、`typed-markup-probe`、`table-formula-edit-probe`、`windowed-formula-paste-default` |
| 6 | [`Editor::importWebPage`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L7105-L7197) | 剪贴板延迟读取劫持选区 | `window-input-probe`、`web-import-probe` |
| 7 | [`Editor::installDefinition`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L3694-L3800) | 定义位置早于或晚于引用时恢复不一致；相邻声明错位、跨行引用链与重做错位；嵌套列表和松散列表重做丢失结构 | `code-layout-probe` |
| 8 | [`Editor::installFenceProjection`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L3350-L3396) | 围栏更新后选区反向、重做失效 | `code-layout-probe`、`cold-source-probe` |
| 9 | [`Editor::leaveSourceLine`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L3801-L3921) | 跨容器 E 离行时吞掉未发布的围栏；定义位置早于或晚于引用时恢复不一致 | `code-layout-probe`、`code-shading-1.25`、`code-shading-1.5`、`code-shading-1.75`、`code-shading-2`、`windowed-code-layout` |
| 10 | [`Editor::prepareFenceProjection`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L3308-L3346) | 围栏先行孤立、粘贴或输入后重开不一致 | `code-layout-probe`、`code-shading-1.25`、`code-shading-1.5`、`code-shading-1.75`、`code-shading-2`、`windowed-code-layout`、`semantic-cycle-probe` |
| 11 | [`Editor::publishLanguage`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L4751-L4763) | 语言字段和终端换行丢失 | `code-toolbar-probe`、`markdown-newlines-probe`、`source-style-probe` |
| 12 | [`Editor::publishTerminal`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L10357-L10381) | 围栏增宽与末行段落先后、退出回缩及撤销 | `code-layout-probe` |
| 13 | [`Editor::reconcileFences`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L3442-L3476) | 围栏先行孤立、粘贴或输入后重开不一致 | `code-layout-probe`、`code-shading-1.25`、`code-shading-1.5`、`code-shading-1.75`、`code-shading-2`、`windowed-code-layout`、`semantic-cycle-probe` |
| 14 | [`Editor::setInlineCode`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L4920-L5023) | 退出代码后丢混合字体 | `inline-exit-probe` |
| 15 | [`Editor::typeBlockPrefix`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L5959-L6013) | 按键自动转换后局部拼写和空行变化 | `typed-markup-probe` |
| 16 | [`Editor::typeDelimiter`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L6110-L6255) | 按键自动转换后局部拼写和空行变化 | `typed-markup-probe` |
| 17 | [`Editor::typeTask`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L6014-L6045) | 按键自动转换后局部拼写和空行变化 | `typed-markup-probe` |
| 18 | [`Editor::wirePageDocument`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L3922-L4017) | 输入法通知越过本次修改范围；相邻声明错位、跨行引用链与重做错位 | `typed-markup-probe`、`code-layout-probe` |
| 19 | [`Editor::writeCellRange`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L9215-L9280) | 表格多段 E 编辑写进实体或相邻字段 | `code-layout-probe` |
| 20 | [`Editor::writeVerbatim`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L8528-L8570) | 新建代码块吞围栏换行 | `code-layout-probe` |
| 21 | [`FormulaPanel::place`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/formulapanel.h#L330-L457) | 公式浮窗定位、选中及大小 | `formula-dialog-zoom-probe`、`inline-formula-align-probe`、`typed-markup-probe` |
| 22 | [`JapaneseReading::segment`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/japanesereading.cpp#L186-L296) | 日语分词和上下文选读 | `dictionary-probe` |
| 23 | [`Logical::BodyOwners::bindFence`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/bodyowners.h#L126-L189) | 新建代码块吞围栏换行 | `code-layout-probe` |
| 24 | [`Logical::BodyOwners::bindLines`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/bodyowners.h#L193-L276) | 围栏先行孤立、粘贴或输入后重开不一致；跨容器 E 离行时吞掉未发布的围栏；定义位置早于或晚于引用时恢复不一致；无文字行、空段和标签导致错改后续定义 | `code-layout-probe`、`code-shading-1.25`、`code-shading-1.5`、`code-shading-1.75`、`code-shading-2`、`windowed-code-layout`、`semantic-cycle-probe` |
| 25 | [`Markdown::InlineRows::text`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/inlinescope.h#L167-L226) | 未配对符、转义、跨行 HTML 和 CSS；无文字行、空段和标签导致错改后续定义 | `markdown-input-probe`、`formula-auto-dialog-probe`、`code-layout-probe`、`typed-markup-probe` |
| 26 | [`Markdown::SourceLines::damaged`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/markdownreader.cpp#L564-L841) | 未配对符、转义、跨行 HTML 和 CSS；定义位置早于或晚于引用时恢复不一致 | `markdown-input-probe`、`formula-auto-dialog-probe`、`code-layout-probe`、`typed-markup-probe` |
| 27 | [`Markdown::SourceLines::protect`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/markdownreader.cpp#L843-L872) | 未配对符、转义、跨行 HTML 和 CSS | `markdown-input-probe`、`formula-auto-dialog-probe`、`code-layout-probe`、`typed-markup-probe` |
| 28 | [`Markdown::SourceLines::restore`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/markdownreader.cpp#L874-L897) | 未配对符、转义、跨行 HTML 和 CSS | `markdown-input-probe`、`formula-auto-dialog-probe`、`code-layout-probe`、`typed-markup-probe` |
| 29 | [`Markdown::writeTable`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/markdowntable.h#L6-L53) | 表格样式和对齐保存错误 | `table-interaction-probe`、`table-save-probe`、`source-format-probe` |
| 30 | [`MarkdownSourceEdit::invalidateSyntax`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/markdownsourceedit.h#L125-L130) | 局部重载、语义行及语法索引残留 | `semantic-cycle-probe`、`long-document-probe` |
| 31 | [`MonoMetrics::fittedScale`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/monometrics.h#L191-L265) | 混排缩放等长耗时超限 | `zoom_benchmark.py` |
| 32 | [`Readings::annotate`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/readings.cpp#L238-L336) | 日语分词和上下文选读 | `dictionary-probe` |
| 33 | [`Rendering::Render::Images::request`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/storage/imagefiles.cpp#L230-L279) | 正文图像缓存重入及旧帧污染 | `viewpoint-probe` |
| 34 | [`Rendering::Render::Images::retain bool (Visible)`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/render.h#L123-L125) | 正文图像缓存重入及旧帧污染 | `viewpoint-probe` |
| 35 | [`Rendering::Render::Images::retain bool (Visible, Current)`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/render.h#L108-L122) | 正文图像缓存重入及旧帧污染 | `viewpoint-probe` |
| 36 | [`Rendering::ViewportFlow::bind`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/viewportflow.h#L829-L887) | 混排缩放等长耗时超限 | `zoom_benchmark.py` |
| 37 | [`Rendering::ViewportFlow::ensure`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/viewportflow.h#L683-L715) | 混排缩放等长耗时超限 | `zoom_benchmark.py` |
| 38 | [`Rendering::ViewportLayout::install`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/viewportlayout.h#L200-L347) | 正文图像缓存重入及旧帧污染 | `viewpoint-probe` |
| 39 | [`SourceFormat::InlineContext::scan`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/sourceformat.cpp#L946-L949) | 引用块或列表内表格未定位 | `code-layout-probe` |
| 40 | [`SourceFormat::PieceText::applyChanges`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/sourceformat.cpp#L839-L852) | 源码样式与原字节保留 | `source-style-probe` |
| 41 | [`SourceFormat::References::bind`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/sourceformat.cpp#L36-L185) | 相邻声明错位、跨行引用链与重做错位；无文字行、空段和标签导致错改后续定义 | `code-layout-probe` |
| 42 | [`SourceFormat::cellParagraphs`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/sourceformat.h#L363-L381) | 表格多段 E 编辑写进实体或相邻字段 | `code-layout-probe` |
| 43 | [`SourceFormat::fieldsOf`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/sourceformat.cpp#L1055-L1088) | 实体、复选框及表格内竖线破坏结构；表格多段 E 编辑写进实体或相邻字段；引用块或列表内表格未定位 | `markdown-input-probe`、`body-line-probe`、`table-formula-save-probe`、`code-layout-probe` |
| 44 | [`SourceFormat::tableCells`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/sourceformat.cpp#L1536-L1548) | 实体、复选框及表格内竖线破坏结构 | `markdown-input-probe`、`body-line-probe`、`table-formula-save-probe` |
| 45 | [`SourceFormat::transform`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/sourceformat.cpp#L1187-L1527) | 语言字段和终端换行丢失；实体、复选框及表格内竖线破坏结构；引用块或列表内表格未定位 | `code-toolbar-probe`、`markdown-newlines-probe`、`source-style-probe`、`markdown-input-probe`、`body-line-probe`、`table-formula-save-probe`、`code-layout-probe` |
| 46 | [`UndoHistory::State::restore`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/undohistory.h#L756-L815) | 嵌套列表和松散列表重做丢失结构 | `code-layout-probe` |
| 47 | [`UndoHistory::foldDependents`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/undohistory.h#L1605-L1649) | 相邻声明错位、跨行引用链与重做错位 | `code-layout-probe` |
| 48 | [`UndoHistory::foldProjection`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/undohistory.h#L1534-L1572) | 嵌套列表和松散列表重做丢失结构 | `code-layout-probe` |
| 49 | [`UndoHistory::step`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/undohistory.h#L1688-L1901) | 跨视图撤销检查点丢失；公式单元格历史与基线 | `source-checkpoint-probe`、`table-formula-edit-probe`、`windowed-formula-paste-default` |
| 50 | [`WritingPage::applyMonoMetrics`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/writingpage.h#L1250-L1451) | 代码行高、网格、行号及横滚条错位 | `code-layout-probe`、`windowed-code-layout`、`code-shading-1.25`、`code-shading-1.5`、`code-shading-1.75`、`code-shading-2` |
| 51 | [`WritingPage::clearsOwner`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/writingpage.h#L5389-L5395) | 空文档首字残留行内代码或 E | `replacement-format-probe` |
| 52 | [`WritingPage::codeGrid`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/writingpage.h#L1877-L1884) | 代码行高、网格、行号及横滚条错位 | `code-layout-probe`、`windowed-code-layout`、`code-shading-1.25`、`code-shading-1.5`、`code-shading-1.75`、`code-shading-2` |
| 53 | [`WritingPage::displayGutter`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/writingpage.h#L2183-L2205) | 混排缩放等长耗时超限 | `zoom_benchmark.py` |
| 54 | [`WritingPage::eraseText`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/writingpage.h#L5401-L5436) | 空文档首字残留行内代码或 E | `replacement-format-probe` |
| 55 | [`WritingPage::inputMethodEvent`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/writingpage.h#L5852-L6021) | 输入法通知越过本次修改范围 | `typed-markup-probe` |
| 56 | [`WritingPage::insertPlainText`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/writingpage.h#L4216-L4226) | 分隔线上输入与表格写回 | `typed-markup-probe`、`table-command-save-probe` |
| 57 | [`WritingPage::officeLists`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/writingpage.h#L3780-L3817) | Office 列表与网页图片缺失 | `markdown-clipboard-probe`、`heading-image-probe`、`web-import-probe` |
| 58 | [`WritingPage::pasteMime`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/writingpage.h#L4475-L4484) | 剪贴板延迟读取劫持选区 | `window-input-probe`、`web-import-probe` |
| 59 | [`WritingPage::selectionMime`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/writingpage.h#L3939-L4125) | 源码模式与 E 复制时污染字面文本 | `code-layout-probe`、`link-format-probe` |
### 关联待查（105）

| 序号 | 生产函数 | 历史现象 | 核对入口 |
| ---: | --- | --- | --- |
| 60 | [`ClipboardInput::Target::current`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/clipboardinput.h#L31-L37) | 剪贴板延迟读取劫持选区 | `window-input-probe`、`web-import-probe` |
| 61 | [`CodeScroll::place`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/codescroll.cpp#L218-L241) | 代码行高、网格、行号及横滚条错位 | `code-layout-probe`、`windowed-code-layout`、`code-shading-1.25`、`code-shading-1.5`、`code-shading-1.75`、`code-shading-2` |
| 62 | [`CodeScroll::reusable`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/codescroll.cpp#L541-L576) | 混排缩放等长耗时超限 | `zoom_benchmark.py` |
| 63 | [`Dictionary::lookup`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/dictionary.cpp#L584-L645) | 日语分词和上下文选读 | `dictionary-probe` |
| 64 | [`Editor::applyDefaultScriptFonts`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L1342-L1365) | 退出代码后丢混合字体 | `inline-exit-probe` |
| 65 | [`Editor::commitMarkup`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L6280-L6313) | 按键自动转换后局部拼写和空行变化 | `typed-markup-probe` |
| 66 | [`Editor::deferBodyExport`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L359-L368) | 无文字行、空段和标签导致错改后续定义 | `code-layout-probe` |
| 67 | [`Editor::describeBodyInput`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L8972-L9013) | 新建代码块吞围栏换行 | `code-layout-probe` |
| 68 | [`Editor::editFormula`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L5055-L5062) | 公式浮窗定位、选中及大小 | `formula-dialog-zoom-probe`、`inline-formula-align-probe`、`typed-markup-probe` |
| 69 | [`Editor::exitInlineCode`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L5024-L5036) | 代码和正文切换后的着色或缩进 | `inline-exit-1.65-1`、`tab-grid-probe`、`windowed-tab-grid` |
| 70 | [`Editor::flushContent`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L10596-L10871) | 导出截断或旧版本 | `export-test` |
| 71 | [`Editor::freezeWrittenBody`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L10409-L10412) | 围栏增宽与末行段落先后、退出回缩及撤销 | `code-layout-probe` |
| 72 | [`Editor::importBody`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L4039-L4112) | 导出截断或旧版本 | `export-test` |
| 73 | [`Editor::inputRun`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L6259-L6279) | 按键自动转换后局部拼写和空行变化 | `typed-markup-probe` |
| 74 | [`Editor::insertRule`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L6084-L6102) | 分隔线上输入与表格写回 | `typed-markup-probe`、`table-command-save-probe` |
| 75 | [`Editor::leaveEditedFence`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L337-L345) | 围栏增宽与末行段落先后、退出回缩及撤销 | `code-layout-probe` |
| 76 | [`Editor::literalParagraph`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L2525-L2535) | 按键自动转换后局部拼写和空行变化 | `typed-markup-probe` |
| 77 | [`Editor::noteFenceEdit`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L303-L306) | 围栏增宽与末行段落先后、退出回缩及撤销 | `code-layout-probe` |
| 78 | [`Editor::pairedLiteral`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L3580-L3605) | 跨容器 E 离行时吞掉未发布的围栏 | `code-layout-probe`、`code-shading-1.25`、`code-shading-1.5`、`code-shading-1.75`、`code-shading-2`、`windowed-code-layout` |
| 79 | [`Editor::pasteSourceRows`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L3480-L3538) | 围栏先行孤立、粘贴或输入后重开不一致 | `code-layout-probe`、`code-shading-1.25`、`code-shading-1.5`、`code-shading-1.75`、`code-shading-2`、`windowed-code-layout`、`semantic-cycle-probe` |
| 80 | [`Editor::plainOffsetForSource`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L2380-L2386) | 光标切换视图丢位置或方向 | `source-cursor-probe`、`semantic-cycle-probe` |
| 81 | [`Editor::projectDraft`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L3193-L3287) | 局部重载、语义行及语法索引残留 | `semantic-cycle-probe`、`long-document-probe` |
| 82 | [`Editor::projectSourceSection`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L3090-L3178) | 局部重载、语义行及语法索引残留 | `semantic-cycle-probe`、`long-document-probe` |
| 83 | [`Editor::publishSourceGaps`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L10388-L10405) | 源码样式与原字节保留 | `source-style-probe` |
| 84 | [`Editor::publishTableCommand`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L9333-L9444) | 分隔线上输入与表格写回 | `typed-markup-probe`、`table-command-save-probe` |
| 85 | [`Editor::publishTableFormats`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L9781-L9850) | 表格样式和对齐保存错误 | `table-interaction-probe`、`table-save-probe`、`source-format-probe` |
| 86 | [`Editor::readRepair`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L3642-L3670) | 定义位置早于或晚于引用时恢复不一致 | `code-layout-probe` |
| 87 | [`Editor::reloadRows`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L11155-L11256) | 局部重载、语义行及语法索引残留 | `semantic-cycle-probe`、`long-document-probe` |
| 88 | [`Editor::relocateView`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L11128-L11152) | 光标切换视图丢位置或方向 | `source-cursor-probe`、`semantic-cycle-probe` |
| 89 | [`Editor::replaceSection`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L3041-L3089) | 围栏更新后选区反向、重做失效 | `code-layout-probe`、`cold-source-probe` |
| 90 | [`Editor::retainReferenceFormat`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L3674-L3690) | 嵌套列表和松散列表重做丢失结构 | `code-layout-probe` |
| 91 | [`Editor::saveWrittenBody`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L10494-L10522) | 无文字行、空段和标签导致错改后续定义 | `code-layout-probe` |
| 92 | [`Editor::scriptFontChanges`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L1311-L1341) | 退出代码后丢混合字体 | `inline-exit-probe` |
| 93 | [`Editor::serializeCellSlice`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L9042-L9109) | 表格样式和对齐保存错误 | `table-interaction-probe`、`table-save-probe`、`source-format-probe` |
| 94 | [`Editor::showSourceText`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L479-L540) | 光标切换视图丢位置或方向 | `source-cursor-probe`、`semantic-cycle-probe` |
| 95 | [`Editor::sourcePositionForPlain`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L2387-L2393) | 光标切换视图丢位置或方向 | `source-cursor-probe`、`semantic-cycle-probe` |
| 96 | [`Editor::spellVerbatim`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L8571-L8595) | 新建代码块吞围栏换行 | `code-layout-probe` |
| 97 | [`Editor::stepHistory`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L8353-L8361) | 跨视图撤销检查点丢失 | `source-checkpoint-probe` |
| 98 | [`Editor::typeEmphasis`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L5857-L5939) | 按键自动转换后局部拼写和空行变化 | `typed-markup-probe` |
| 99 | [`Editor::typeHorizontalRule`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L6068-L6083) | 分隔线上输入与表格写回 | `typed-markup-probe`、`table-command-save-probe` |
| 100 | [`Editor::writeFrame`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/editor.h#L9148-L9210) | 分隔线上输入与表格写回 | `typed-markup-probe`、`table-command-save-probe` |
| 101 | [`Formatting::replacementFormat`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/formatting.h#L522-L534) | 空文档首字残留行内代码或 E | `replacement-format-probe` |
| 102 | [`Formula::TeX::Layout::stretch`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/texsvg.cpp#L194-L237) | 矩阵拉伸渲染空隙 | `formula-stretch-probe` |
| 103 | [`Formula::maskMarkdown`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/formulasource.h#L102-L197) | 实体、复选框及表格内竖线破坏结构 | `markdown-input-probe`、`body-line-probe`、`table-formula-save-probe` |
| 104 | [`JapaneseReading::contextualParts`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/japanesereading.cpp#L104-L120) | 日语分词和上下文选读 | `dictionary-probe` |
| 105 | [`JapaneseReading::earlierHead`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/japanesereading.cpp#L125-L149) | 日语分词和上下文选读 | `dictionary-probe` |
| 106 | [`Logical::BlockSummary::fencePeer`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/blocksummary.h#L276-L294) | 跨容器 E 离行时吞掉未发布的围栏 | `code-layout-probe`、`code-shading-1.25`、`code-shading-1.5`、`code-shading-1.75`、`code-shading-2`、`windowed-code-layout` |
| 107 | [`Logical::BlockSummary::visitReferenceCandidates`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/blocksummary.h#L236-L240) | 定义位置早于或晚于引用时恢复不一致 | `code-layout-probe` |
| 108 | [`Logical::BodyOwners::cell`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/bodyowners.h#L392-L411) | 表格多段 E 编辑写进实体或相邻字段 | `code-layout-probe` |
| 109 | [`Logical::BodyOwners::cellParagraph`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/bodyowners.h#L414-L432) | 表格多段 E 编辑写进实体或相邻字段 | `code-layout-probe` |
| 110 | [`Logical::BodyOwners::hides`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/bodyowners.h#L280-L284) | 定义位置早于或晚于引用时恢复不一致 | `code-layout-probe` |
| 111 | [`Logical::BodyOwners::projectedStructure`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/bodyowners.h#L86-L123) | 围栏先行孤立、粘贴或输入后重开不一致 | `code-layout-probe`、`code-shading-1.25`、`code-shading-1.5`、`code-shading-1.75`、`code-shading-2`、`windowed-code-layout`、`semantic-cycle-probe` |
| 112 | [`Logical::SemanticLines::fenceWindow`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/semanticlines.h#L358-L378) | 局部重载、语义行及语法索引残留 | `semantic-cycle-probe`、`long-document-probe` |
| 113 | [`Markdown::InlineRows::Row::literal`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/inlinescope.h#L81-L98) | 未配对符、转义、跨行 HTML 和 CSS | `markdown-input-probe`、`formula-auto-dialog-probe`、`code-layout-probe`、`typed-markup-probe` |
| 114 | [`Markdown::InlineRows::continuations`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/inlinescope.h#L275-L295) | 围栏先行孤立、粘贴或输入后重开不一致 | `code-layout-probe`、`code-shading-1.25`、`code-shading-1.5`、`code-shading-1.75`、`code-shading-2`、`windowed-code-layout`、`semantic-cycle-probe` |
| 115 | [`Markdown::InlineRows::shield`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/inlinescope.h#L299-L317) | 未配对符、转义、跨行 HTML 和 CSS | `markdown-input-probe`、`formula-auto-dialog-probe`、`code-layout-probe`、`typed-markup-probe` |
| 116 | [`Markdown::appendEmptyParagraphs`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/markdownreader.cpp#L542-L553) | 语言字段和终端换行丢失 | `code-toolbar-probe`、`markdown-newlines-probe`、`source-style-probe` |
| 117 | [`Markdown::closedCss`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/cssbalance.h#L8-L30) | 未配对符、转义、跨行 HTML 和 CSS | `markdown-input-probe`、`formula-auto-dialog-probe`、`code-layout-probe`、`typed-markup-probe` |
| 118 | [`Markdown::paragraphStyle`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/markdown.h#L1224-L1260) | 表格样式和对齐保存错误 | `table-interaction-probe`、`table-save-probe`、`source-format-probe` |
| 119 | [`Markdown::read`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/markdownreader.cpp#L899-L1178) | 实体、复选框及表格内竖线破坏结构；代码和正文切换后的着色或缩进 | `markdown-input-probe`、`body-line-probe`、`table-formula-save-probe`、`inline-exit-1.65-1`、`tab-grid-probe`、`windowed-tab-grid` |
| 120 | [`MarkdownSourceEdit::createMimeDataFromSelection`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/markdownsourceedit.h#L450-L453) | 源码模式与 E 复制时污染字面文本 | `code-layout-probe`、`link-format-probe` |
| 121 | [`MarkupKernel::emptyOwner`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/markupkernel.h#L30-L32) | 按键自动转换后局部拼写和空行变化 | `typed-markup-probe` |
| 122 | [`MonoMetrics::fitRun`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/monometrics.h#L412-L453) | 代码行高、网格、行号及横滚条错位 | `code-layout-probe`、`windowed-code-layout`、`code-shading-1.25`、`code-shading-1.5`、`code-shading-1.75`、`code-shading-2` |
| 123 | [`Office::exportDocument`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/office.h#L921-L942) | 导出截断或旧版本 | `export-test` |
| 124 | [`RawCode::FenceBoundary::read`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/fenceboundary.h#L44-L60) | 围栏先行孤立、粘贴或输入后重开不一致 | `code-layout-probe`、`code-shading-1.25`、`code-shading-1.5`、`code-shading-1.75`、`code-shading-2`、`windowed-code-layout`、`semantic-cycle-probe` |
| 125 | [`RawCode::LanguageField::read`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/rawcode.h#L62-L70) | 语言字段和终端换行丢失 | `code-toolbar-probe`、`markdown-newlines-probe`、`source-style-probe` |
| 126 | [`Rendering::Render::Images::bind`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/storage/imagefiles.cpp#L128-L142) | 正文图像缓存重入及旧帧污染 | `viewpoint-probe` |
| 127 | [`Rendering::Render::Images::forget`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/storage/imagefiles.cpp#L119-L126) | 正文图像缓存重入及旧帧污染 | `viewpoint-probe` |
| 128 | [`Rendering::Render::Images::storeDisplay`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/storage/imagefiles.cpp#L220-L228) | 正文图像缓存重入及旧帧污染 | `viewpoint-probe` |
| 129 | [`Rendering::ViewportFlow::restoreShape`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/viewportflow.h#L634-L646) | 混排缩放等长耗时超限 | `zoom_benchmark.py` |
| 130 | [`Rendering::ViewportLayout::rebaseAnchor`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/viewportlayout.h#L74-L111) | 光标切换视图丢位置或方向 | `source-cursor-probe`、`semantic-cycle-probe` |
| 131 | [`Rendering::alignGrid`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/viewportflow.h#L17-L34) | 代码行高、网格、行号及横滚条错位 | `code-layout-probe`、`windowed-code-layout`、`code-shading-1.25`、`code-shading-1.5`、`code-shading-1.75`、`code-shading-2` |
| 132 | [`SourceEdit::Edit::stage`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/edit.h#L831-L831) | 源码样式与原字节保留 | `source-style-probe` |
| 133 | [`SourceEdit::InputRange::bindCommit`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/edit.h#L266-L273) | 输入法通知越过本次修改范围 | `typed-markup-probe` |
| 134 | [`SourceEdit::InputRange::restrictChange`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/edit.h#L289-L308) | 输入法通知越过本次修改范围 | `typed-markup-probe` |
| 135 | [`SourceFormat::CellCode::CellCode`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/sourceformat.h#L337-L359) | 表格多段 E 编辑写进实体或相邻字段 | `code-layout-probe` |
| 136 | [`SourceFormat::InlineContext::scanWithParents`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/sourceformat.cpp#L951-L1017) | 引用块或列表内表格未定位 | `code-layout-probe` |
| 137 | [`SourceFormat::InlineContext::tableContinuation`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/sourceformat.cpp#L1032-L1040) | 引用块或列表内表格未定位 | `code-layout-probe` |
| 138 | [`SourceFormat::PieceText::boundary`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/sourceformat.cpp#L801-L813) | 多窗切换无效的 QStringView 长度 | `multi-window-probe` |
| 139 | [`SourceFormat::formatTable`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/sourceformat.cpp#L1151-L1184) | 表格样式和对齐保存错误 | `table-interaction-probe`、`table-save-probe`、`source-format-probe` |
| 140 | [`SourceFormat::processStyles`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/sourceformat.cpp#L1616-L1709) | 源码样式与原字节保留 | `source-style-probe` |
| 141 | [`SourceFormat::tablePayload`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/sourceformat.cpp#L1021-L1027) | 引用块或列表内表格未定位 | `code-layout-probe` |
| 142 | [`SourceFormat::tableTaskPrefix`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/sourceformat.h#L384-L392) | 实体、复选框及表格内竖线破坏结构 | `markdown-input-probe`、`body-line-probe`、`table-formula-save-probe` |
| 143 | [`SourceFormat::wholeFields`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/document/sourceformat.cpp#L1094-L1129) | 实体、复选框及表格内竖线破坏结构 | `markdown-input-probe`、`body-line-probe`、`table-formula-save-probe` |
| 144 | [`UndoHistory::State::capture`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/undohistory.h#L730-L755) | 嵌套列表和松散列表重做丢失结构 | `code-layout-probe` |
| 145 | [`UndoHistory::atCheckpoint`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/undohistory.h#L1154-L1157) | 跨视图撤销检查点丢失 | `source-checkpoint-probe` |
| 146 | [`UndoHistory::foldDefinition`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/undohistory.h#L1586-L1601) | 相邻声明错位、跨行引用链与重做错位 | `code-layout-probe` |
| 147 | [`UndoHistory::preservePrevious`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/undohistory.h#L1524-L1529) | 围栏更新后选区反向、重做失效 | `code-layout-probe`、`cold-source-probe` |
| 148 | [`UndoHistory::projectClosed`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/undohistory.h#L1576-L1583) | 相邻声明错位、跨行引用链与重做错位 | `code-layout-probe` |
| 149 | [`UndoHistory::projection`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/undohistory.h#L1415-L1447) | 围栏更新后选区反向、重做失效 | `code-layout-probe`、`cold-source-probe` |
| 150 | [`UndoHistory::recordInput`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/undohistory.h#L1109-L1145) | 输入法通知越过本次修改范围 | `typed-markup-probe` |
| 151 | [`WritingPage::alignBodyBaselines`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/writingpage.h#L1632-L1642) | 公式单元格历史与基线 | `table-formula-edit-probe`、`windowed-formula-paste-default` |
| 152 | [`WritingPage::alignTabGroups`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/writingpage.h#L1775-L1825) | 代码和正文切换后的着色或缩进 | `inline-exit-1.65-1`、`tab-grid-probe`、`windowed-tab-grid` |
| 153 | [`WritingPage::beginReplacement`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/writingpage.h#L5215-L5231) | 空文档首字残留行内代码或 E | `replacement-format-probe` |
| 154 | [`WritingPage::canResizeImage`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/writingpage.h#L519-L528) | 公式浮窗定位、选中及大小 | `formula-dialog-zoom-probe`、`inline-formula-align-probe`、`typed-markup-probe` |
| 155 | [`WritingPage::commitPaste`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/writingpage.h#L4488-L4511) | 剪贴板延迟读取劫持选区 | `window-input-probe`、`web-import-probe` |
| 156 | [`WritingPage::displayedFormulaFrame`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/writingpage.h#L6209-L6219) | 公式浮窗定位、选中及大小 | `formula-dialog-zoom-probe`、`inline-formula-align-probe`、`typed-markup-probe` |
| 157 | [`WritingPage::insertClipboard`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/writingpage.h#L4512-L4712) | 剪贴板延迟读取劫持选区 | `window-input-probe`、`web-import-probe` |
| 158 | [`WritingPage::normalizeClipboardHtml`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/writingpage.h#L4713-L4741) | Office 列表与网页图片缺失 | `markdown-clipboard-probe`、`heading-image-probe`、`web-import-probe` |
| 159 | [`WritingPage::normalizeWebBody`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/writingpage.h#L4158-L4195) | Office 列表与网页图片缺失 | `markdown-clipboard-probe`、`heading-image-probe`、`web-import-probe` |
| 160 | [`WritingPage::preparePastedImages`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/writingpage.h#L3617-L3731) | Office 列表与网页图片缺失 | `markdown-clipboard-probe`、`heading-image-probe`、`web-import-probe` |
| 161 | [`WritingPage::refreshReading`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/writingpage.h#L6341-L6352) | 日语分词和上下文选读 | `dictionary-probe` |
| 162 | [`WritingPage::selectionPlainText`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/writingpage.h#L3859-L3900) | 源码模式与 E 复制时污染字面文本 | `code-layout-probe`、`link-format-probe` |
| 163 | [`WritingPage::sourceClipboardMarkdown`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/writingpage.h#L4312-L4363) | 源码模式与 E 复制时污染字面文本 | `code-layout-probe`、`link-format-probe` |
| 164 | [`WritingPage::webImages`](https://github.com/serial2007/Guidance/blob/4b357102febabd00d77f3b97843d64ef11b9fa81/src/editor/writingpage.h#L4368-L4413) | Office 列表与网页图片缺失 | `markdown-clipboard-probe`、`heading-image-probe`、`web-import-probe` |
