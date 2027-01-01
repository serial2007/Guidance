# Guidance 直接编辑与屏幕更新核验

核验报告入口是 [IntentTrace.from_open](IntentTrace.v)。它把操作声明、[具体解码器](OwnerView.v) 和[通用版本轨迹](TransferClosure.v) 接到同一次判定，前提和可信边界见 [ASSUMPTIONS.md](ASSUMPTIONS.md)。剪贴板、版本与显示的接合见 [TRANSFER.md](TRANSFER.md)。本轮覆盖范围见[写入证明的范围与依据](PROGRESS.md)。[统一模型的推导和缺口](UNIFIED.md) 逐条列出单列删除的前提、多处写回的适用范围和仍需精化的 C++ 路径。运行 `python3 -B formal/check.py --audit /tmp/guidance-proof-audit` 可以导出全仓库证明依赖图。

[命题](STATEMENT.md) 以一次调用为单位，重开一致性是推论。最外层的源码、输入、剪贴板和历史端点都是有限字符串。每个字符位置对应一个 UTF-16 代码单元，字符串没有隐含的末尾段落标记。允许空串、损坏语法、重复字符串和未配对的代理单元。文件系统中的字节编码另有转换边界。

[混合内容的往返定理](InlineOwners.v) 从实际编码的 UTF-16 串恢复逻辑段落、对象和代码块。对正文操作，`D′` 指编辑完成后的结果。[语义操作](IntentTape.v) 单独约束可改变的结构边界。原生操作如何产生授权声明仍是证明义务。未被改动的原文仍由原文范围与存活页的定理约束。

## 复核

在仓库根目录运行以下命令。使用 Python 3 和 clang.cindex、Clang、CMake、Ninja、pkg-config、项目所需的 Qt 6 开发文件和 Rocq Corelib 9.3.1。无需单独安装 Stdlib。

```sh
python3 -B formal/check.py
```

独立检查器对全部模块输出可信上下文。[check.py](check.py) 核对公理、类型层级、递归安全、正性和索引假设。当前核准的索引项仅为 Corelib 的 `eq` 与 `eq_true`。声明为公理的常量即使没有被选作主定理的依赖，也不能通过验收。

加上 `--audit 目录` 后，[只读分析器](audit/proofgraph.ml) 在独立进程中读取内核项。需要 OCaml 编译器和 Rocq 的开发接口。输出包括以下文件。

- `kernel-context.txt` 保存独立检查器的原始上下文。`manifest.json` 记录生产源码指纹、证明与提取脚本摘要、编译顺序和工具版本。`generated/` 保存本次检查的 Clang 翻译结果。
- `interfaces.csv` 汇总命题定义、函数类型和记录构造器。
- `proofs.html` 和 `derivation.csv` 可查定理、推导次序和引用。JSON 另列非定理定义、归纳类型和构造器。
- `binders.csv` 列出类型中的量词、内层条件、命题定义体中的乘积以及函数参数。隐式设置来自 Rocq 的参数元数据。位于前提内部的条件只在该前提的作用域中解释。
- `applications.csv` 按直接应用的位置记录证明中传给本项目命题的条件和函数实参。局部变量可能来自入参或分支内推导。部分应用的未传参数可能由上层继续提供。这里不按名字判断哪个前提已在 C++ 中成立。

图中的引用不能代替对用户意图、观察有效性或代码翻译的证明。计数按出现位置统计，相同条件可在多处出现。内联化、谓词别名、间接调用和模式分支还应结合声明及证明项检查。

### 定界符如何定位

这里有三个独立的证明义务。扫描器必须从输入判定定界符是否存在和出现在哪个位置。光标映射必须把第几次出现与该次出现的完整原文区间关联起来。写回必须使用这个区间，并且在原文改变后按新上下文重新判定配对。仅凭两次渲染相同或替换未越界，推不出这三条性质。

| 路径 | 已核验的性质 | 边界 |
| --- | --- | --- |
| [DelimiterLocation.v](DelimiterLocation.v) | `paired`、`no_invented_pair`、`unique_pair` 对方括号标签、圆括号目标和尖括号标签证明匹配的充要条件、缺失和唯一性。转义、引号和嵌套深度参与决策。 | [location.py](location.py) 从 Clang 提取 [Location::close](../src/document/location.h) 的循环，单步来自 [locationkernel.h](../src/document/locationkernel.h)。外层给出候选位置和可读范围。空白分类按模型的 `white` 解读。 |
| [FormulaLocation.v](FormulaLocation.v) 和 [FormulaCodec.v](FormulaCodec.v) | `source_exact` 推出原始公式的边界。`writer_domain` 覆盖四种普通候选和受保护形式，`full_round_trip` 从写出串与任意后缀推回相同的 TeX、显示模式和精确宽度。 | 须把公式入口绑定到未被其他作用域占用的原文位置。Qt 读数、第三方解析、实际排版及跨块遮蔽仍有独立义务。 |
| [AnchorGuard.v](AnchorGuard.v)、[AnchorStream.v](AnchorStream.v) 和 [AnchorSeries.v](AnchorSeries.v) | 从完整 Markdown 链接解出目标、标题和交替出现的文字、公式、代码与图片，验证替换后整串内容和撤销。 | 覆盖逐单元编码的标签。可读简写、额外样式及 Qt 片段归组需要单独接合。 |
| [CodeStream.v](CodeStream.v) 与 [CodeIndex.v](CodeIndex.v) | 由整串原文恢复相邻代码、公式与图片的内容和顺序，删除中间区间时重建接缝并保持两翼。 | 已归约的对象流不涵盖所有外层样式。C++ 实际观测的代码区间仍须与原文中计算出的区间一致。 |
| [BlockCodec.v](BlockCodec.v) 与 [CodeField.v](CodeField.v) | 由完整独立围栏块、表格中的代码字段恢复语言和正文。 | 单元格按未附样式的编码器路径建模，跨列和 CSS 另行处理。 |
| [ObjectStream.v](ObjectStream.v) 和 [RecoveryStream.v](RecoveryStream.v) | 任意公式与图片序列从拼接原文恢复相同的对象键与出现顺序。替换一段对象后，重读和撤销共用同一对切口。 | 图片键以路径、说明、编码前标题字段和规范化尺寸为界。旋转记录的生成、复杂样式、代码与容器的组合不在此结论内。 |
| [DelimiterFamilies.v](DelimiterFamilies.v) | `tick_position` 鉴定同宽反引号串和下一个段内配对。`exact_discharge` 证明强调、下划线、删除线连续标记完整出栈的条件。`nested_tags` 对任意深度的同名、异名标签森林证明配对顺序和行号。 | 反引号以已分好的最长串为输入。强调使用 [SourceLayers.v](SourceLayers.v) 的栈，标签森林以已经分类的有序事件为输入。 |
| [RawLocations.v](RawLocations.v) | `raw_location`、`literal_location`、`sheet_location`、`sheet_spelling` 证明词法模型中的完整结束串、竞争起点和 CSS 状态下的首个有效结束位置。 | 不包含 Qt 正则表达式引擎的实现。 |
| [DelimiterRows.v](DelimiterRows.v) | `display_binding` 证明公式内第一个换行对应整个公式的结束位置，以及下一次物理断行。`pipe_or_end` 从原始分栏结果反推首个未转义竖线或字段终点。 | 只覆盖原始分栏。表头列数与复杂字段的选择另见 [MathScope.v](MathScope.v)。代码围栏的原始行、首个合法闭合行见 [FenceLexer.v](FenceLexer.v) 和 [SourceRows.v](SourceRows.v)。 |
| [DelimiterCuts.v](DelimiterCuts.v) 和 [DelimiterTrace.v](DelimiterTrace.v) | `image_edges` 把图片前缀、标签和链接目标合成一个区间。`every_token`、`index_correct` 和 `after_requests` 对每次出现证明切片、替换和逆操作。重复文本、相同的对象占位符不需要唯一。`copy_occurrence` 证明有序区间平移保留原对象。 | 使用原文词法流及保留哪些条目的谓词。`after_requests` 对源码操作序列产生的新字符串重建索引。尚未证明每次实际 Qt 通知、差异对齐和稀疏光标映射都构造了这一索引。 |

源码接线检查只限定提取对象。运行时的 MD4C 事件、字节到 UTF-16 的全部转换、先后遮蔽的等价性、引用式图片、跨行混合标记及编辑后重新分段仍需逐函数精化。原文两翼保持相同也不能推出接缝处的 Markdown 含义不变。

### 主入口 · 从字符串到所有格式的稳定显示

主定理是 [EditClosure.v](EditClosure.v) 的 `local_equals_reopened`。它对同一个任意字符串同时处理单行和多行格式，包含表格、围栏、公式、CSS、链接、注音、图片和损坏行。不同格式没有分开假设，也不要求调用者事先指出文本中的范围。每一步可改变视图配置。结论包含实际提交的模型文档、重读字符串、结构与整帧相等，以及每个区间的逐位置样式和粗体按钮状态与独立遍历一致。

[SourceEffects.v](SourceEffects.v) 从嵌套栈计算实际属性。内层显式声明优先，同一组 CSS 中后写的声明优先，缺省才向外查找。`after_strong` 证明关闭粗体后紧随的代码继承弹栈后的环境。仍有效的外层样式保留。`reset_is_final` 证明显式取消粗体压过外层。闭合运算、按钮判断和切片命中分别有独立的局部引理，最终定理不接收这些引理的结果作为参数。`EffectProgram` 从 [effectkernel.h](../src/document/effectkernel.h) 的 Clang 语法树提取。实际编辑器从选择范围到源码替换的所有 Qt 信号与文件编码过程尚未逐指令验证。

交互路径同时生成字形序列和格式序列，按序合并。`no_truncation` 与 `exact_glyphs` 证明两者不会因错长而少交一段。重开路径直接遍历解析后的行、格子和片段，不消费旧绘制键。`all_paint` 连接两条路径。源码模式按物理行显示完整原文，独立由 `source_view_all_rows` 验证。几何使用 [Rendering.v](Rendering.v) 的逻辑度量，结论不延伸到原生字体光栅化或平台像素。

[EditClosure.v](EditClosure.v) 的入口接受初始字符串、编辑请求序列、存储切分位置、显示配置和大小上限。源码可以为空、损坏或未完成。没有词法观察函数、错误标签、正确配对、单元格数量、目标视图或更新范围参数。量词覆盖 [StringEditor.v](StringEditor.v) 中的所有请求。观察时机是已提交输入后的稳定显示，输入法预编辑、尚未离开的 E 行与临时光标单独处理。

交互侧从 `DirectUpdate.invoke` 的实际结果开始。每步重新计算结构和定义环境，按上下文及行组键复用解析结果。[SourceWindow.v](SourceWindow.v) 比较新旧判定单元，先找公共前后缀，再检查后缀的远端依赖是否可平移。按 `beforeRegion` 和 `afterRegion` 扩大分析区间后，只对中段执行 `sweep`，从旧判定中保留未受影响的两翼。当前输入与后文的链接定义可以相距任意远。任何结果为 E 的单元都显示原始内容，不能留下部分成功解析的对象。

重开侧只从存储片段拼回字符串，按容器路径逐行配对围栏，重新建组，按连通分量归并错误，重新生成绘制指令。两侧共用可执行的格式语法。定理比较编辑目标、读回字符串、原文覆盖及整个逻辑帧，包含表格位置、文字装饰、对象载荷、错误行、行框与绘制键。该命题证明同一套语法在两种执行路径下一致，无法替代对语法本身的规范审查。

`source_view_all_rows` 验证源码模式下的物理行覆盖，表格分列、隐藏定义和围栏均不能减少源码行。`local_equals_reopened` 允许每一次请求都使用不同的显示配置，改变配置后不复用上一配置的绘制结果。最后的参考画面只取得重读字符串和最后的配置。

#### 解析顺序

1. [SourceBlocks.v](SourceBlocks.v) 从物理行和完整的列表、引用路径判定围栏。已配对的代码载荷不参与内部标记识别，未配对的起始行单独判 E。表格须有表头和分隔行，字段按实际列数和转义、代码、公式占用范围分配。各单元格的段落独立处理。
2. 只在允许的范围内识别跨行对象。已闭合公式等对象的载荷优先于内部看似标题或列表的字符。先收集链接定义再解析引用，前向引用也可定位。无配对的起始标记不能吞掉后续独立结构。
3. [SourceMarkup.v](SourceMarkup.v) 对尚未占用的位置使用从 `InlineKernel::leading` 提取的分派。先区分换行、HTML、反引号、图片、标签与目标，公式先于普通反斜线转义，然后是强调、字段分隔符与普通字符。字符串、注释和嵌套属性按各自的闭合规则消费。HTML 实体名来自工程中的 `htmlentities.h`，数字实体按 Unicode 标量范围检查。多行标签属性里的换行只在解析副本上折叠，已损坏行和代码载荷保留原始换行。[SourcePriority.v](SourcePriority.v) 证明所选分支是顺序中第一个成立的分支，并核对全部词元拼回原文。
4. [SourceLayers.v](SourceLayers.v) 保留外层归属，处理嵌套、代码与公式、图片、链接、注音及 CSS。跨行依赖先归并再发布，活跃错误只影响所属作用域。正常文字和 E 文字不能混合成为同一单元的输出。

#### 生产代码核对

`formal/check.py` 从 C++ 提取纯决策，检查控制流和数据来源。`syntaxsource.py` 从原生读取器取得支持的标签、原始 HTML 边界、文字装饰及属性词汇。下面的附加核对需 OCaml 编译器和带测试目标的构建目录。它在 Rocq 内核校验成功后运行。

```sh
cmake -S . -B build -G Ninja -DGUIDANCE_BUILD_TESTS=ON
python3 -B formal/check.py --compare
```

[SourceReport.v](SourceReport.v) 只读取模型结果。`native_probe_connection` 验证用于对照的报告来自相同逻辑帧。原生 `GuidanceReader` 使用应用本身的 `GuidanceSupport`。两者分别接收相同原文，比较去除换行后的文字、逐 UTF-16 位置的七个字符效果位、E 原文、表格和单元格计数、代码、标题、引用、列表、公式载荷、图片与链接。相邻同格式对象即使被合到一个 Qt 片段也按出现次数比较。没有将原生输出输入 Rocq 或作为定理前提。数学定理覆盖任意有限字符串，原生对照只覆盖实际运行的输入与所列字段。MD4C 和 Qt 的全部实现、字体栅格化、TeX 像素以及每个 GUI 事件的调用绑定没有得到逐函数等价证明。

剪贴板使用完整编辑片段及其原图引用进行内部粘贴。外部客户可选 HTML、独立文件或单张位图。`picture_delivery` 检查单张位图与文件的提供条件，`clipboard.py` 核对应用发布分支。文件系统资源和目标客户端最终选择的 MIME 类型属于外部行为。

### 规约、实现和未闭合的连接

- [MarkdownGrammar.v](MarkdownGrammar.v) 定义方言的词法与块级推导。隐藏行仍占据原文位置。[RawSource.v](RawSource.v) 从物理行重算容器和围栏归属。
- [LocalRows.v](LocalRows.v) 从旧帧和操作实参构造更新。[LiveEdit.v](LiveEdit.v) 组合实时路径。[EditSpecification.v](EditSpecification.v) 定义参考语义。`formal/compare/Independence.v` 提取可达计算项，`check_isolation` 检查实时路径是否依赖参考答案。
- [FencedCommand.v](FencedCommand.v) 的 `blank_site_call` 和 `blank_dispatch` 从旧源码区间、物理换行数量和段落参数计算插入点与两端拼写。[BlockClosure.v](BlockClosure.v) 的 `command_frame` 把这一命令接到实时更新、读回、撤销与重做。[commands.py](commands.py) 核对段落样式、前缀转换、空段命令的准备和发布。仍需证明原生所有者索引总能找到正确的区间、Qt 总会投递合法操作，及提交失败时视图不会与旧版本脱节。
- [WriteSpec.v](WriteSpec.v) 独立列出直接写入端口的预期接线。总检查从同一份有源码指纹的 Clang 清单生成 `NativeEntries` 与 `WriteNative`，生成后者时不读取规约。[WriteClosure.v](WriteClosure.v) 分调用方验证完整有序列表相等，覆盖接收对象、参数表达式和已提取的条件。`python3 -B formal/lvs.py` 提供逐项诊断。这个结论不保证变量运行时的值、早退条件、间接调用和回调可达性。
- [RowOwnership.v](RowOwnership.v) 验证整行错误的原文、列覆盖、快照与字段重新分配后的错误隔离。一个列数冲突的数据行在表内按整行保留，后续行仍使用原表头。`arity_conflict` 用原生门以外的列数条件描述损坏，`matching_arity` 在任意后缀上证明正常行仍按原表头分列。离开修复行时只把所属表格与附属 CSS 用于重新解释，写入仍以原文中被编辑的行内区间为限。[IMEFrame.v](IMEFrame.v) 的 `empty_commit_preserves_selection` 区分取消预编辑和真正的删除。
- [TablePlacement.v](TablePlacement.v) 对同一表格所有切片证明自动居中判定一致。给定相同视口宽度、列宽总和及非居中位置，任意缓存命中与重建组合都给出相同横坐标。[placement.py](placement.py) 核对实际源表前后段、投影视图的属性传输、宽度计算入口与缓存拒绝条件。标题等结构独占一行，不能因为刚输入时还没有导入标记就让整张表靠左。普通同行文字仍会取消自动居中。原生列宽求解、字形度量和 Qt 提供的文档边界仍属外部观测。
- 尚需核验实际编辑命令到模型、语法和排版结果到绘制指令的精化关系。只有完全由 Render 决定的像素输出被排除在目标之外。当前模型的定理不能直接外推到完整程序。

### 编辑区域外的原文

原位置和新位置可以不同。例如在第一行插入一个字符，后文的绝对偏移会增加。证明要追踪每个幸存位置的来源，并检查字值和次序。比较两段文字的显示效果无法发现等价改写。

- [Outside.v](Outside.v) 的 `from_retained` 把实际保留区间生成的授权接到多段写入。对于通过检查的任意替换序列，所有保留的原文单元在新字符串中都有对应位置，值相等，次序严格递增。`during_session` 把这条性质沿多次编辑传递，下一步使用上一步映射后的位置。
- [FenceFinish.v](FenceFinish.v) 的 `finished_body` 从三枚标记开始，结合 [FenceWidth.v](FenceWidth.v) 的 `least_safe_payload`，证明选出的标记能包住全部载荷，任何更短的合法标记都会提前闭合。两个标记原来的长度可以不同。收窄的写入只删除各自多出的尾段。语言字段、缩进、行尾空格、内部载荷和外部段落都保留。两个切口的字符边界从实际标记推导。正文内改过的块在离开、保存或切换到源码前结束编辑，单纯切换视图和源码模式里手写的宽度不触发收窄。
- [Scopes.v](Scopes.v) 的 `change_field` 证明一个已经定位的单元格内替换只影响该子串，逆替换恢复原文。`isolated_replacement` 证明改变一个格子的损坏状态不会改变两侧解析单元的错误标记。两者分别处理源码和显示。

### 从表格原文推导写入位置

只证明子串替换保留两侧字符，会漏掉重新分格的错误。在 `|$|a|` 第一格末尾插入竖线或反斜线，原来的分隔符和第二格仍逐单元不变，旧写法重读却分别得到三格和一格。[TableInput.v](TableInput.v) 保留这两个命题，随后对新写入规则给出正向证明。

| 路径 | 证明与前提 |
| --- | --- |
| 首行、列分隔行、任意数据行 | [TableFrame.v](TableFrame.v) 的 `frame_edges` 从前缀和实际物理行求边界，`cursor_from_wire` 把解析器产生的第几列与原文位置相连。`located_edit` 证明在修复格编码下，任意载荷的替换与重读不改变相邻格和首尾段。 |
| 修复格 | [fields.py](fields.py) 检查实际编码循环和反转义分支。[TableInput.v](TableInput.v) 的 `arbitrary_repair_arity` 对任意输入证明编码后所需的列边界均保留，`literal_roundtrip` 证明转义和段落标记可还原。定理中的行有显式外侧竖线，格内使用修复格编码。任意现存 Markdown 的原始字段先要按其实际语法分格。 |
| 修改表格结构 | [GridCommand.v](GridCommand.v) 覆盖工具栏动作、整行与整列的选择、插删位置、幸存的行列归属及尺寸相同时的来源检查。[tableframe.py](tableframe.py) 核对结构命令绑定的对象或幸存边界、原有尺寸、发布顺序和相对偏移。命令对象和位置由 Qt 提供。 |
| 格内对象与格式 | [CellSpelling.v](CellSpelling.v) 的 `exact_fragments` 和 `object_in_field` 对任意片段划分检查选中的字符与元数据。该结论止于送入 Markdown 写入器的参数和对象分派。公式、图片、代码、注音各自内部的全部编码规则仍有独立的证明义务。 |
| 格内代码叠加粗体、斜体、删除线 | [Emphasis.v](Emphasis.v) 中 `cannot_swallow` 证明不同强调组合不能共用同一组标记。`direct_code_in_table` 从表格重读得到原列位置，写入带强调的行内代码，验证前后原文、起止标记及三个属性位。`reread_native_column` 在没有额外裸分隔符的原生字段上重新分列，再从新列的两侧读回强调标记。`table_code_roundtrip` 单独覆盖修复格编码，避免将其转义规则套给原生代码。 |
| 格内代码与多个段落 | [InlineScope.v](InlineScope.v) 核对完整代码格的所有权、段落实体的转义奇偶和等长反引号配对。[MathScope.v](MathScope.v) 的 `required_edges`、`complete_fields`、`ambiguous_fields` 区分必要分隔符、含竖线的公式及列数冲突。 |
| 多段单元格内的修复 | [CellParagraph.v](CellParagraph.v) 的 `at_point` 从输入位置计算段落序号和对应源码区间。每个显示段由不含 LF 的字符序列组成，任意段数、重复内容、空段和行内对象都允许。`multi_repair` 将物理段定位与 `RangeBuilder::middle` 的实际裁切相接，证明写回和逆写入不越过该段，重读保留输入。`complete_peer` 和 `quoted_entity` 区分下一段内已配对的反引号和代码本身包含的段落实体。条件是分段器交付的字段和显示段数相等，分段相等本身不能证明每个语法插件的解析正确。 |

这里的原文单元是逻辑字符串的 UTF-16 单元。授权正确、显示命中正确、物理编码及换行还原正确是不同命题。上述结果没有证明每个 GUI 入口都把用户意图转成了恰好的保留区间，也没有把文件编码器的所有分支作为定理前提暗中放行。

### 跨行结构与修复行

[ScopeBoundaries.v](ScopeBoundaries.v) 的 `arbitrary_splice` 对新旧长度不同、边界可增删的任意区间，求出两侧仍然独立的解析范围。删除最后一道隔离边界后，相邻两段可能需要一起复查。`exact_write` 证明复查范围扩张不增加写权限。若链接定义改变了远处的解析结果，受影响的引用也属于新的解析输入。

| 证明文件 | 机器检查的边界 |
| --- | --- |
| [ContainerScope.v](ContainerScope.v) | 列表、引用的祖先栈与缩进，制表符跨列余量，父容器结束时释放围栏，紧凑列表在块对象后恢复普通行。比较局部重接与重新解析时使用完整上下文。 |
| [MathScope.v](MathScope.v) | 行内及块公式的闭符、转义、缓存、表格列数、整格公式候选及隔离范围。表格和围栏作为边界阻断跨行扫描。 |
| [InlineScope.v](InlineScope.v) | MD4C 事件的字节归属、嵌套标记、损坏检测、跨行链接和引用定义。诊断用的屏蔽串保留长度和换行位置。 |
| [Scopes.v](Scopes.v) | 跨行 HTML 标签的压栈弹栈、CSS 引号与注释、括号栈、单元格局部标签、错误行占位和跨类型区间闭包。`joined_damage` 对任意输入区间流证明逐行扫描和按连通分组统一判定相同。`all_units` 证明每个单元恰好出现一次。 |

程序内核的布尔和自然数表达式由 [check.py](check.py) 从 Clang 语法树转换。[scopes.py](scopes.py)、[containerscope.py](containerscope.py)、[mathscope.py](mathscope.py) 和 [inlinescope.py](inlinescope.py) 核对使用这些表达式的分支、参数、切片、状态推进和调用次序。Qt 字符串操作按值语义解释，正则匹配结果和 MD4C 的事件是外部观测。证明覆盖这些事件进入程序之后的规则。它不验证 MD4C 自身的完整文法、所有界面回调的实际投递、任意复杂表格命令生成的授权或平台像素。

[emphasis.py](emphasis.py) 另行核对行内代码的 C++ 标记位、合并条件、反引号选择及强调包装顺序。强调读回是对实际写出字符串两端的独立分析，不使用 Qt 字体和渲染结果作前提。反引号宽度和加垫后的载荷任意。定理保证强调标记不丢失，不推定每一种外部 Markdown 方言都会按相同优先级解释内部载荷。

### E 的识别、离行和恢复

E 表示保留物理源码供用户修复。正在修改时允许暂时显示已经补齐的源码。离行会触发一次检查，实际交付前重新核对当前行和文档。若光标在回调执行前返回，保留 E 并等下次离行。

**接回原结构是单独的证明义务。** [StableRejoin.v](StableRejoin.v) 的 `rejoin_all` 从新旧解析单元及其依赖边界求出要重算的左右范围，截取旧输出、重算中间部分并移动后缀。结果与整段重新扫描的有序单元和 E 标志一致。`stable_content` 将结果接到授权写入和分片重读。两者允许行数变化和格式叠加。若远处的定义改变了识别结果，那里的证据也要更新。

| 恢复路径 | 接回与重读 |
| --- | --- |
| 完整数据行脱离表格 | [GridDeletion.v](GridDeletion.v) 的 `arbitrary_corruption` 从原始字符串的任意区间构造损坏和复原，允许插入、删除、替换及重复的空格子。重读字段数并计算随后可以接回的连续行数。`restore_from_caret` 另验证行尾多一个星号的退格场景。星号只出现在这一类回归定理中，生产判断只读结构。 |
| 表前编辑与列宽 | [GridRepair.v](GridRepair.v) 的 `frame_limit_sound` 证明既有表格及附属 CSS 限制前一笔编辑的右端点。`preceding_change_keeps_layout` 把新位置连接到旧表格首字符的来源，证明原有列宽记录跟随幸存表格。该结论依赖事前索引绑定到了正确的原始帧。 |
| 表格离行发布 | [gridrepair.py](gridrepair.py) 提取 `restoreTableRows` 及原表与暂留 E 行的绑定。[GridRepair.v](GridRepair.v) 检查 CSS 与表头的只读上下文、帧尺寸相符、投影窗口、撤销和重做。表格需要恢复成同一容器内连续且列数相符的行，解析器和 Qt 返回的实际行列数是独立观测。 |
| 表外追加输入 | [tableappend.py](tableappend.py) 检查新增表格开闭位置和表外输入授权。`retained_frame` 与 `append_owned` 证明后续输入不掩盖表格闭边，尾部插入有原样逆操作。 |
| 围栏、列表、引用续行 | [ContainerRejoin.v](ContainerRejoin.v) 核对嵌套结构、内容切片、续行归属和撤销重做，见 `inserted_rejoins`、`bounded_delivery`。 |
| 块公式与行内公式 | `math_rejoins` 从实际第一个闭符恢复显示类型和公式载荷，结合 [MathRepair.v](MathRepair.v) 的非空内容和未提前闭合条件、[RecoveryPaths.v](RecoveryPaths.v) 的离行判定。 |
| 跨行行内标记与 HTML/CSS | [InlineRejoin.v](InlineRejoin.v) 的 `inline_leave_reopen` 和 `html_css_leave_reopen` 核对连续结构、内容、标签栈和重读结果。引用定义另见下面的分组更新与历史证明。 |

这些定理检查解析单元、内容和格式角色。进入模型的 MD4C 事件、Qt 提供的帧和字体几何仍需独立核对。不能由此推出任意原始文本都能产生正确的外部事件或任意平台下的像素完全相同。

| 结构 | 识别和恢复的证明 |
| --- | --- |
| 表格 | [Recovery.v](Recovery.v) 的 `edit_leave_reopen` 从输入串的分列位置到离格后的显示。损坏的格子仍是 E，健康的格子按表格行内文法恢复。独立段落对该字段的判定无权影响结果。相邻格的内容可重复、含错误和对象。 |
| 围栏、列表与引用 | [ContainerRepair.v](ContainerRepair.v) 的 `projected_roles` 给出未闭合、补齐、撤销、重做、重开对应的 E 标志。`nested_peers` 证明真实内容和替代成一行普通字符的内容可以得到相反的配对结论。 |
| 行内与块公式 | [MathRepair.v](MathRepair.v) 的 `any_scan` 覆盖任意扫描结果。`field_repair` 和 `block_repair` 从有正文、没有更早闭符且没有转义最后切口的载荷推导补齐结果。空公式和仍有其他未修复标记的内容单独分类。 |
| HTML、CSS | [StyleRepair.v](StyleRepair.v) 按带名字的嵌套栈、引号、注释、转义和括号状态计算待补内容。已读到错配闭符时，单纯在末尾追加并不能修复，需在原处改正。行内标签不能越过独立段落认领远处闭符。 |
| 链接、引用定义、跨行行内标记 | [InlineRepair.v](InlineRepair.v) 从真实标记事件的范围进入 E 判定。修复后重新解释相交部分，保留独立的后继行和隐藏的定义文本。 |
| 引用在正文或表格，定义在前或在后 | [References.v](References.v) 的 `client_write`、`independent_cell` 和 `reparse_client` 分别核对隐藏行的源码长度、同一次解析中每格的错误位，以及按照原顺序提供定义。完整定义不占显示行，光标仍停留在 E 行时暂时保留原位置。 |
| 在另一行补全定义 | [RefProjection.v](RefProjection.v) 的 `reverse_exact`、`installed_text` 检查依赖行从后往前更新，删除定义的显示行时保留相邻段或根段。[RefHistory.v](RefHistory.v) 的 `one_undo_one_redo` 和 [RefProjection.v](RefProjection.v) 的 `one_entry` 将定义与分散的依赖行纳入同一步历史。 |
| 已有跨行链接与待恢复的 E 同时出现 | [ReferenceChain.v](ReferenceChain.v) 的 `held_or_ready` 证明同一连续区间只有首个换行拥有合并权。在 E 行暂时保留原文时，内部任意后缀都不能提前合并。`boundary` 和 `hidden_barrier` 检查隐藏声明和空行隔离。 |
| 行内代码和围栏 | [ReferenceChain.v](ReferenceChain.v) 的 `payload_bound` 与 `span_break` 使用 C++ 中同一个 `joinedBreak` 决策。解析器对这两者都报告代码文本，只有行内代码可以合并内部的物理换行，围栏中的换行保留。 |
| 依赖候选查询 | [RefCandidates.v](RefCandidates.v) 的 `exact_schedule` 和 `emit_occurrence` 对任意树形比较按摘要剪枝与依次读取当前行的结果。实际行里包含左方括号、链接或图片时必须保留候选资格。回调产生的片段和当前树中已记录的行是该证明的输入。 |
| 源码与可见位置 | [OwnerCursor.v](OwnerCursor.v) 的 `physical_rank_is_not_body_rank` 说明只要有一个不产生文字的前置组，按物理行序号配对就能选错源码。`address` 和 `exact_repair` 由有序解析事件和 E 行内位置导出编辑地址，证明写入只替换目标区间、逆写恢复原文，覆盖空内容和重复文本。输入事件中的可见文字、暂留状态和 HTML 片段输出来自外部解析及当前视图。 |
| 列表与引用中的表格 | [GridScope.v](GridScope.v) 的 `same_owners`、`broken_owner` 检查表格续行的祖先关系。`absolute_column` 和 `arbitrary_nested_cells` 将剥离结构缩进后的列位置换回原始行的位置。 |
| 列表编辑的撤销与重做 | [ListHistory.v](ListHistory.v) 的 `exact_groups`、`folded_and_replayed` 核对完整列表的父子交错与回放。`compatible_roles` 和 `preserves_local_binding` 检查结构变化时使用新列表格式，相容时保留段落样式和新文档的本地归属。 |
| 一次更新改变多个依赖段的行数 | [RefProjection.v](RefProjection.v) 的 `reverse_groups`、`definition_position`、`update_order` 检查块组的逆序更新、定义行重定位和删除顺序。[RefHistory.v](RefHistory.v) 的 `no_partial_group`、`registered_exactly_once` 和 `projection_positive` 检查历史区间只按完整块组扩张，保留已投影的宽度。[References.v](References.v) 的 `scheduled_context` 将真实块组起点接到有序定义列表。 |

[recovery.py](recovery.py) 从 C++ 检查两次光标判断、表格上下文、源码提交、已有历史的扩展、段落替换、行号、重排与重绑顺序。[RecoveryPaths.v](RecoveryPaths.v) 将各类识别结果接入这些分支。定理区分回调已到达和仍在等待，区分作用域可复用和来源已失效。对新解析结果的证明不包含操作系统必定投递某次回调这一假设，也不等于每个 Qt 字形的像素证明。

引用定义的外部边界是 MD4C 的回调、标签归一化及目标值。[references.py](references.py) 核对隐藏段的识别、逐物理行索引及正文绑定。[refprojection.py](refprojection.py) 检查已绑定正文组和独立表格段的筛选与替换。[refhistory.py](refhistory.py) 核对历史端点的折算。分组证明覆盖任意数量的已定位依赖项，尚未证明任意复合容器都能完整生成这些依赖项。用 `code-layout-probe` 检查键盘、输入法和粘贴两端的实际行为，分别比较输入中、离行、撤销、重做与重开。

容器内可能同时存在多种 E。普通未完成标记、反引号围栏和波浪号围栏按来源分别计数，同一棵行索引负责选出候选位置。格内 E 不参与外层围栏配对。候选只能扩大检查范围，闭符是否有效仍要用两端及其间的实际原文判断。缺少祖先、正文跨越了容器终点、同长的另一张表格或相邻的其他错误行，都不能代替原来的配对依据。

### 函数入口与证明范围

[entries.py](entries.py) 从 Linux 主程序编译单元中提取函数、重载及其内部回调。接收对象占第一项，回调的参数单独记录。源码、构建命令或工具链变化会触发重新扫描。每次核验自动生成 `build/formal/NativeEntries.v`，直接把同一份内容交给 Rocq。单独查看入口可运行 `python3 -B formal/entries.py`，生成文件不入库。

[UnifiedEdit.v](UnifiedEdit.v) 的 Invocation 将入口和对应参数类型绑定，every_argument 检查参数编解码。布尔值、带符号位置、可空字符串、光标和部分枚举有专用表示，其他原生对象保留类型标签和未解释的状态。slice_from_call 把 publishSlice 的真实形参接到源码区间验证。request_frame 验证已归约为 Request 的操作的直接更新和差异覆盖。尚未归约的调用没有默认的空实现。

`build/formal-entries.json` 给出入口的定义位置、签名和直接调用。候选集合从 Edit 发布、持久化草稿与 Qt 正文写入反向查找。回调在外层候选中也记一次，两个计数不可直接相加。`mentioned_in` 只列出手写证明中直接提及此名称的文件。入口存在、被引用、某个分支得到证明和整函数得到证明是四种不同的结果。外部动态调用、模板展开以及平台接口的完整行为仍需分别核验。

### 逐函数验证

| 实现入口 | 已核验的命题 | 当前边界 |
| --- | --- | --- |
| `Editor::authorText`、`PlannedInput::prepare`、`acknowledges` | [PlannedInput.v](PlannedInput.v) 的 plan_from_editor、prepare_from_call、wide_ack、prepared_undo_and_frame 连接有符号参数、选择方向、原文切口、历史端点和逐点更新。backing_coordinate 检查先求片段内偏移再加存储基址 | 直接计划用于源码和有原文位置的字面行。协议以 Qt 只读观察值为输入。多段结构编辑、未匹配通知的后续处理和所有未归约的调用仍须验证 |
| `Editor::publishSlice`、`publishFrozen` | [SourceCall.v](SourceCall.v) 覆盖候选拼接、存储检查、版本校验、冻结拼写、多个区间的授权和保留 | 旧元数据的 `reconcileOwners` 函数体、对象解码与实际绘制未全部接入。存储层会拒绝包含未配对代理单元的新片段 |
| `Editor::stepHistory`、`UndoHistory::step`、`SourceEdit::Edit::restore` | [HistoryEntry.v](HistoryEntry.v) 的 editor_checkpoint_frame 串接活动视图分派、完整检查点栈和画面模型。preflight_from_call 核对混合栈准备 | 完整版本栈的结论不能直接推广到普通片段、表格、注音历史或加载器回调 |
| `ScriptFonts`、`Formatting::appendTextFormats`、`resolveInput`、`insertProse` | [ScriptFace.v](ScriptFace.v) 验证继承、UTF-16 遍历、切片拼接、非重叠区间和目标字体，并检查向 Qt 提交的参数和顺序 | 输入文本按调用期间的只读快照解释。访问者重入改写文本、Qt 的实际格式落地和字形绘制不在这组定理内 |
| `WritingPage::eraseText`、`clearsOwner` | [Erasure.v](Erasure.v) 核对整篇或整条错误行的选区、普通属性继承、段落标记与输入格式。[ErasureFrame.v](ErasureFrame.v) 的 erase_from_invocation、clear_frames 连接清空、后续输入、撤销重做和逐点更新 | 整篇转移针对非空的连续显示根、原导出非空、清空后导出为空且授权覆盖原文的情形。可见长度与原文长度独立。尚未证明每一种富格式输出及原生回调均满足这组条件 |

清空操作的提取器 [erasure.py](erasure.py) 检查段落和插入点在同一个编辑单元中的恢复顺序，并核对 `OriginRuns` 全范围删除时的叶片拼接、外侧裁剪和空根分支。lower_exact 比较实际二分查找与逐片计数，覆盖任意数量、任意正长度的连续片段。页的范围使用已经加上偏移的逻辑位置。稀疏历史映射、冷页解码、任意中间区间的物理重平衡以及 Qt 读回的布局值仍需单独验证。

已知文字输入统一按原始文档、选择范围、载荷和版本生成计划。对已绑定的单个字面行，`Edit::applyText` 私下准备候选，`UndoHistory::projectInput` 持有原根并启动显示，回调先取得真实载荷，逐项匹配后才复用候选。连续文件字节在读取时生成。检查器同时核对先后顺序和参数。当前尚有富格式、复杂选区及未绑定行使用原生通知记录更改，不能由此宣称所有界面编辑已统一。

脚本使用 GNU C++17 和发布构建的 NDEBUG、QT_NO_DEBUG 宏，从 Clang 语法树生成临时 Rocq 模块。它收集 formal 目录的全部 .v 文件，用 rocq dep 排序并核对模块集合，再依次编译和运行 rocq check。生成器列在 [check.py](check.py) 的 main 中。Closed under the global context 说明所列定理不依赖额外公理。该结论只适用于输入给内核的命题。Python 提取器、Clang 的语法树和外部库的值语义仍是可信边界。

清点需要已配置好的 Ninja 构建目录 build 和 Python 的 clang.cindex 绑定。

```sh
python3 -B formal/scope.py
```

清单保存在 build/formal-scope.json。它按源码位置列出当前平台生产翻译单元的函数定义和直接调用。build/formal-writers.json 从 Edit::install 反查直接调用关系。source 按限定名称合并同名重载，记录每个候选名称的一条最短路径。entry_signatures 按定义位置区分各个重载，列出 Clang 符号、函数类型、接收对象类型和参数名及类型。publication_boundary 列出从类外进入发布方法的已知调用点。临时导入文档也在其中。定义回调的外层函数可能仅注册回调。计数不代表已验证的函数数目，模板实例、动态分派、Qt 信号槽和跨进程调用也不能靠直接调用清单穷尽。

## 从一次输入到一次屏幕发布

| 要核对的性质 | 证明入口 | 具体内容 |
| --- | --- | --- |
| 输入没有合法性预设 | [StringEditor.v](StringEditor.v) 的 input_total、next_call_unaffected、legal_edit_commits | 从任意两个带符号端点和字符串计算选区。正向、反向、空区间共用同一写入规约。非法请求不改变后续调用的起点，合法请求必须执行 |
| 选区和原生通知 | [Restriction.v](Restriction.v) 的 no_wider_grant、wide_notification、split_notice | 对任意被接受的通知证明其写入区间包含在授权内。左右多报任意未改内容、是否报告末尾标记分别量化。以任意新旧字符串证明捕获到的实际写入值与拼接结果相同 |
| 可直接写入的连续文字 | [LiteralSpan.v](LiteralSpan.v) 和 [MappedOffset.v](MappedOffset.v) 的 complete_offset、safe_offset | 允许原始映射缺失、重复和乱序。精确刻画选区内每一个位置与左右接缝何时连续，证明选区和原文的终点都不会超长 |
| 多段写回 | [NativeEdit.v](NativeEdit.v) 的 native_all_edits、notification_to_source 与 [Proposal.v](Proposal.v) 的 one_authority、stage_proposal | 对替换列表归纳。证明所有成功写入都可分解为授权区间与逐单元不变的保留区间，也证明任意合法分解都能生成预期结果 |
| 源码授权 | [KeptRuns.v](KeptRuns.v) 的 retained_safe、grant_progress、raw_selection 与 [Grants.v](Grants.v) 的 persistent_frontier、single_exact | 对保留片段核对新旧两套坐标。单次源码选区的授权来自两侧幸存片段。合法的空插入点与紧邻的非空修改可依次通过，不能吃掉中间的保留片段 |
| 版本与所有权 | [Gap.v](Gap.v) 和 [Publication.v](Publication.v) | 对同一组授权区间证明两种写回程序产生相同的字符串。树复用共同边缘不会改变结果。内容准备前后分别校验，期间有其他提交时，旧操作不会覆盖新版本 |
| 打开和外部刷新 | [Reload.v](Reload.v) 的 successful_reuse、all_authorized、snapshot_reload | 对任意差异列表证明成功的逐段更新恰好产生外部原文。反向从任意合法编辑构造差异列表，证明可以直接复用。恢复快照与重建存储两条路径在逻辑字符串和缓存上相同 |
| 锚点与选区 | [Selection.v](Selection.v) 的 inside_final_string、both_endpoints | 对所有通过实际 Anchor::apply 校验的偏移，证明更新位置不超过新长度，左右亲和分别适用于替换边界。反向选区保留方向，完全被替换的选区合拢 |
| 延迟重排的选区 | [ProjectionSelection.v](ProjectionSelection.v) 的 actual_direction、retained_reverse、owner_bound | 在重排真正发生时分别取得锚点和活动端点。证明映射后的位置不超出文档，反向选区不会翻转。已知的内部位置按源码映射，其余位置按原有亲和规则移动。行内写入端点只接受原行范围内严格递增的原始偏移 |
| 跨行复制及粘贴 | [BlockSlice.v](BlockSlice.v) 的 every_partition、any_clip、paste_selected_source | 任意行划分的正文线性选区中，选中的每个文字单元和段落分隔符都按次序出现一次。纯源码行的文字载荷进入可编辑文本选区后，给出粘贴结果和两次历史转移的等式 |
| 剪贴板取值和交付 | [PasteInput.v](PasteInput.v) 的 target_iff、selection_exact、expired、paste_frame、current_cut | 选区方向、文档、编辑权限和显示状态在取值前绑定。过期操作不会被撤销或空通知重新激活。空粘贴以及空选区复制、剪切保持原状态。非空文字载荷接入源码、历史和更新模型 |
| 隐藏结构、粘贴、撤销 | [Paths.v](Paths.v)、[Paste.v](Paste.v) | 检查选区、空代码块、跨边界粘贴与历史往返。repair_every_paste 从变化的词法转换开始计算，replace_whole_owner 包含旧对象剩余部分。code_paste_reopens 证明匹配宽度的外层围栏能完整保留任意载荷 |
| 语义与布局 | [Rendering.v](Rendering.v) 的 layout_split、update_covers | 见 EditRender.v 的 incremental_parse，词法入口相同且后缀源码相同才可复用。重新计算后缀的纵坐标和编号。局部编辑的段落邻域不限制语义依赖范围 |
| 更新范围 | [Damage.v](Damage.v) 的 row_coverage、different_pixels_are_written、delivered_frame | 在任意屏幕位置观察有序绘制指令。旧位置与新位置都参加合并。先清除，再按序叠绘。请求的区域和实际收到的绘制事件分别计算 |
| 乱序回调 | [Schedule.v](Schedule.v) 的 order_independent、reopen_after_callbacks | 同一不可变请求可以重复送达、延迟或扩大绘制范围。只有版本匹配的事件能确认覆盖。最终稳定需要当前版本的必要任务实际送达 |
| 图片与位置 | [PixelCache.v](PixelCache.v) 的 arbitrary_replies、published_reduction、only_pruned、exact_release | 针对任意像素载荷，按文件、位置、实例和目标尺寸分别检查。新尺寸可暂时沿用同一资源的预览。旧请求不能覆盖当前位置，测量中断时不能执行任何计划中的淘汰 |
| 可重入绘制 | [FrameLifetime.v](FrameLifetime.v) 的 publication_exact、normal_order、arbitrary_passes、converges | 区分帧的分配身份和编辑的逻辑版本。正文和叠加层都可能被中断。部分绘制可以留下任意值，后续成功绘制须覆盖尚未完成的位置。在此前提下证明稳定结果和实际写入覆盖 |
| 发布过程中又编辑 | [Deferred.v](Deferred.v) 的 restored_window、notice_bounds 和 [EditingDuringPaint.v](EditingDuringPaint.v) 的 direct_sequence | 从原始选区和任意替换串重新计算修改范围。下一次输入可依据刚得到的文档决定。证明累计失效区间涵盖改变的物理行，在任意两次输入之间允许插入任意有限次绘制尝试。固定显示条件下，完成欠缺的绘制后结果与独立参考画面相同 |
| 围栏、语言和原文 | [FenceLexer.v](FenceLexer.v) 的 physical_read、complete_code，[FenceWidth.v](FenceWidth.v) 的 inspect_only_changed、header_context，[Language.v](Language.v) 的 roundtrip | 从字符序列识别顶层围栏。构造的语言字段不能与标记连成更长的围栏。原本闭合的代码块只需检查拼接后变化的完整行即可决定安全宽度。新旧开符都与原闭符首次配对时，语言变化不影响前后的其他行 |
| 菜单编辑 | [Commands.v](Commands.v) 的 arbitrary_slice、language_commit、not_stale | 参数有符号且不预设有效。按已绑定的开放符位置，找到第一个语言字段，显式保留两侧空白、附加属性及其余全文。检查模态对话框返回和刷新待处理输入后的两次有效性判断 |
| 同一末尾的多次插入 | [TerminalEdit.v](TerminalEdit.v) 的 native_postscript、output_size、intermediate_version、deferred_transfer | 所有者内部的修改和闭符增长先完成，段落换行最后追加。任意可表示的合法序列得到完整结果及确切长度。对持有原版本和两套合法范围的历史步骤，恢复其中间源码和显示文字并保留逆向操作 |
| 一次编辑与任意序列 | [DirectUpdate.v](DirectUpdate.v) 的 issue_refines、direct_edit、published_edit、all_direct_updates | 由原生替换程序细化字符串规约。左侧从旧缓存和实际增量操作推导，右侧由新状态独立生成参考画面。对每个位置和任意输入序列归纳 |
| 参数化的函数调用 | [Functions.v](Functions.v) 的 call_law、arbitrary_function、every_result、commit_observable | 任意类型的实参可决定多次读取、分支、输入和异步投递。对任意执行前缀追踪屏幕上任意一点尚欠的重绘和已完成的写入。直接上屏的正向结论同时覆盖插入值、原光标和输入属性、撤销重做及重绘 |
| 保存和重开 | [EditRender.v](EditRender.v)、[DirectUpdate.v](DirectUpdate.v) 的 reread_corollary | 源码按任意物理片段划分、读取、再合并，字符串不变。临时输入结束后，与从新建编辑状态起算的画面比较 |
| 文件换行和签名 | [Endings.v](Endings.v) 的 native_move、wire_round_trip、literal_preserved 与 [Signature.v](Signature.v) 的 round_trip、original_bytes | 按实际保留片段处理 CR、LF 和 CRLF。在输出片段的新接缝防止两个换行合并。UTF-8 文件头单独处理，正文开头的 U+FEFF 必须在解码后仍在原处 |
| 旧样式记录 | [Fields.v](Fields.v)、[BoundarySearch.v](BoundarySearch.v) 和 [Lineage.v](Lineage.v) | 任意旧字段拼写可以原样分解与组装。二分查找按原文归属选取样式，插入对象得到空记录。记录的下标和显示内容不能冒充其原文位置 |

## 生产代码怎样进入证明

- [check.py](check.py) 从 Clang 语法树提取 editkernel.h 和 renderkernel.h 的纯表达式。只接收支持的表达式，检查无符号算术的短路保护。它还读取图层枚举和正文、源码视图的叠绘次序。
- [native.py](native.py) 从 edit.h 中实际的 RangeBuilder::replace、boundary、commit 和 InputRange::editableExtent 提取条件、切片、游标推进、尾段和原生长度换算。调用 appendExact 按成功的精确追加建模。共享存储和逐单元复制由实际 C++ 负责。
- [middle.py](middle.py) 提取 RangeBuilder::middle 的四个循环条件、前后游标的移动和实际返回范围。下标读取必须出现在短路边界检查之后。[Middle.v](Middle.v) 的 every_string 对任意新旧字符串证明两个方向都能从算出的范围构建完整目标。one_source_for_both 把算出的相同两端接到持久化存储的拼接规约。receipt_fits 在原文和新存储都可由目标下标表示时，给出缩窄后位置与长度的上界。这不决定调用者是否拥有整个待比较区间。
- [fences.py](fences.py) 核对 FenceBoundary 的读取、闭合及宽度更新，按剩余字符串解释扫描循环。从 languageEscape 的实际分支生成编码表，按十进制字符引用定义独立的解码器。LanguageField 按水平空白分隔字段。清空语言且后面仍有属性时，用编码后的空格占据首字段，防止下一项变成语言。证明未模拟 MD4C 的字节转换、嵌套容器及 Qt 字体绘制。
- [commands.py](commands.py) 核对语言菜单、原始区间提交、代码行宽度更新和 recordedSpelling 写入顺序。语言编辑的源码结论以已经正确绑定的顶层代码块为起点，要求源行在逻辑坐标中已归一化换行、编码后的结果可表示。视图行号到原文起点的归属、附带独立样式缓存的文档、表格与列表容器的写入路径仍有各自的证明义务。宽度定理求出当前代码块所需的最小安全宽度。更早的开符能否重新配对由 Dependency.v 单独验证。
- [grants.py](grants.py) 检查 Edit 的源码区间构造、stageProposal、replace 与 publishGaps。GapWriter 与普通路径共用 RangeBuilder，存储层可只拼接修改的中间部分。[Gap.v](Gap.v) 证明在公共前后缀相同的条件下两个结果一致。这里尚未将所有正文解析器的语义归属、边界收缩循环和字符命中过程都接入。
- [projection.py](projection.py) 核对 SourceOffsets 在 QList 迭代器上的实例及 project 的区间选择。源码视图的分隔符可能和文件中的拼写不同。[Projection.v](Projection.v) 的 translated_window、projection_splice、insertion_before、insertion_at_end 在已知原文归属的连续片段上，证明首尾偏移、替换结果和插入点亲和性。前提是比较返回的对应关系保留了目标片段。差异算法本身是否选中正确的重复出现位置仍需另外证明。
- [notification.py](notification.py) 读取 Grant::permits 和 InputRange::restrictChange 的语法树，翻译负坐标、窗口包含关系、收窄、容量和回执写入。通知中授权以外的文字须确实没有被修改，不能凭长度断定文本相同。捕获和应用成功的值语义由 Restriction.v 组合。
- [offsets.py](offsets.py) 核对 CursorMap::literal 在生产 QList<int> 上的实例。按实参解码、选择起点、逐单元循环和相邻位置分派。这里证明给定偏移表是否连续。偏移表是否指向正确的原文版本及语法节点，仍要由产生它的解析器保证。
- [adjacent.py](adjacent.py) 读取 DraftLines::Range 的合并条件与两端偏移。[Adjacent.v](Adjacent.v) 在中间版本比较前一操作的插入区与后一操作的删除区。union_no_holes 证明相接或重叠的范围中没有第三段未触及文字，merge_live 证明合并后拼接等于连续执行两次，disjoint_kept 证明中间存在空隙时不会合并。这不决定 Qt 如何划分撤销步骤。
- [history.py](history.py) 核对 EditHistory::transfer 的模板，翻译栈顶选择、逆操作准备与两栈移动的顺序。核对 UndoHistory::step 在已提交端点、配对视图和待恢复原文之间的分派。保存前的中间编辑按原有源码和可见文字解释各自的范围，视图重连令牌保持独立。transfer_roundtrip 对端点类型任意量化。各类对象如何构造正确的逆操作仍是单独的证明义务。
- [publication.py](publication.py) 对照实际的 Edit::current、publish、publishGaps、commit 与 install，检查准备和发布的先后关系、完整状态交换和计数器回绕时更换所有者。[Lifetime.v](Lifetime.v) 的 accepted_iff_no_commit 对任意有限修订号上限、准备前和准备期间任意数量的发布证明，只有两段都没有其他提交且结果就绪才可接受。这里假定同一文档在所属线程发布，弱指针能区分独立的所有权组，原所有权组不被文档之外的强引用延寿。
- [pieces.py](pieces.py) 核对 TextDiff::visitChanges 及其两个调用方。Edit::stageRanges 在旧坐标写入授权范围，PieceText::applyChanges 在新坐标更新私有树。两边同步推进，只接受连续覆盖原文与候选文本的变更序列。外部加载时可以从权威文本重建存储，编辑不具备这一权限。PieceText::replace 按成功时在指定范围拼接、失败时不发布建模。树页分裂、缓存回读和分配失败的底层实现仍需细化。
- [metadata.py](metadata.py) 从 edit.cpp 的字符扫描器和真实 QList 模板实例提取状态转移，核对按序搜索、旧区间换算和字段继承条件。输入是完整、按源序记录的对象位置。JSON 合法性由 Qt 提供。旧格式的识别、对象分词及写回调用方如何生成这些位置还需要独立核验。
- [wire.py](wire.py) 核对 RawOffsets::advance、PhysicalText 和 utf8Document。逻辑与物理片段同源，输入法和编辑入口提交 LF 逻辑文本。在两个原有片段因删除而使裸 CR 后紧接 LF 时，在接缝补一个 LF，解码仍为两次换行。签名定理的输入是已编码的字节序列，未覆盖平台编解码器内部、磁盘故障或竞争写入。
- [anchors.py](anchors.py) 提取 logicalanchors.h 中的 Replacement::valid、Anchor::apply、BlockSlice::of、Span::intersect 和 Span::contains。对数值检查、边界位置、替换后偏移和溢出限制逐项生成定义。
- [clipboardpolicy.py](clipboardpolicy.py)、[clipboardcopy.py](clipboardcopy.py) 和 [clipboardtransfer.py](clipboardtransfer.py) 核对同一选区、导入前标记、实际安装位置与属性。对应的 [ClipboardCopy](ClipboardCopy.v)、[ClipboardReceipt](ClipboardReceipt.v) 和 [ClipboardTrace](ClipboardTrace.v) 分别给出区间裁剪、输入角色保真与写入后的轨迹约束。
- [clipboard.py](clipboard.py) 核对 WritingPage::selectionPlainText 中源码分支的取值范围、分隔符追加和 EditorInput::sourceMime 中的文本格式，提取 selectionMime 在富文本导出前的分派。假定 Qt 交付同一份只读文档的连续文字单元。外部接收程序、系统剪贴板、非标量字符的 UTF-8 表示和混合对象的富文本导出未由此定理覆盖。
- [clipboardkernel.h](../src/document/clipboardkernel.h) 生成 PasteProgram。提取器另核对获取载荷前绑定目标、转换之后的最终核验、剪切发布后的复查、图片等待结束到写入的顺序。剪贴板返回的文字和转换器输出各自可以任意。paste_frame 验证已选择的文字进入逻辑输入后的效果，依赖窗口投递相应的内容变更通知。富文本解析、系统 MIME 实现和每条 Qt 实际插入路径的等价性仍需分别证明。
- [viewport.py](viewport.py) 从 ViewportLayout::install 中提取可比较条件、行框相等条件、有界更新条件和传给区域合并的两个实参。检查实际向外扩展和向外取整的调用形状。未解释的函数语句不能算作已证明。
- [frames.py](frames.py) 读取 Viewpoint 的准备、验证、发布与绘制分支，以及 Render::Images 的绑定、可见性遍历与异步回调。核对绑定令牌、提取条件、两次可见性检查之间的回调顺序、原图与缩略图写入位置、失效后的重新请求。图片结果由所属线程一次性交付，假定弱引用区分不同所有权组。外部文件的版本依据大小、修改时间和元数据变更时间判断，三者不变的外部替换无法据此区分。单个位置的投影把资源编号和绑定编号当作不可变身份，未证明解码器、实际引用计数与全局缓存遍历之间的完整对应。
- [deferred.py](deferred.py) 从 ViewportLayout::Unchanged 提取未动前缀、后缀和待更新长度，核对 documentChanged 收集通知、present 消费范围和重新定位的次序。重入时保留的两段取各次长度的较小值。它们之间的范围用于更新布局索引，不改变写入授权。任意源码输入的连接定理按逻辑字符串的坐标计算通知。富文本界面产生的 Qt 通知到源码范围的转换、视口树中表格分组的重新划分仍有独立的证明义务。
- [IndexedRows.v](IndexedRows.v) 用每类裸闭符的宽度最大值计算前瞻，与参考解析器按序扫描后文的结果比较。证明可复用词法单元的条件、入口围栏何时保留原位置、何时允许共享出口以及相对位置的换算。这里的 maxima 定义给出子树摘要的数学含义，不能把它按列表递归计算的开销算成常数。

## 从源码字符串到围栏配对

- [Dependency.v](Dependency.v) 的 prefix_closed 从旧前缀以空闲状态结束这一事实出发。若其中没有原先未配对、现在能被新行闭合的开符，所有前缀行的词法转移都可复用。first_dependency 对表示旧行角色的平衡索引验证第一次命中及访问开销。两类标记分别保存最小开符和最大裸闭符，包含加宽后的隐藏闭符。wider_analysis 区分重读的窗口和粘贴授权。isolate_cells 说明在已知表格行范围、读取器在空行停下时，解析副本的分隔行能保住后续内容。此引理不覆盖外部 MD4C 的内部实现。
- [address.py](address.py) 从 SemanticLines 的构建、position 和 rowAt 读取每行计数、游标推进和分支，核对长度摘要的相加顺序。[Address.v](Address.v) 的 endpoints 把任意字符串切口对应到行号和行内位置，包括空行、分隔符和文末。both_edges 给出一次替换两个端点共四次下降的上界 4h。最后一行的虚拟换行只计入索引总量，光标不能越过文末。
- [WeightedRows.v](WeightedRows.v) 在同一行节点同时观察长度和配对资格。始建时按读取顺序绑定两项，修改时连同未变的子树一起检查。两种观察共用 RetainedRows.v 的物理分行证明。[SemanticInput.v](SemanticInput.v) 的 position_and_pair 从任意初始逻辑字符串和自适应输入序列出发，在结果的任意切口检查行号、行首位置及从该行开始的首个可用闭符。这里的目标是已给定开符的后继查找，不要求遍历周围的代码块。
- 此索引接受归一化的 LF 文本。已有的孤立代理单元仍占据一个位置。新片段须符合实际接口的 UTF-16 检查且不含 CR。admissible 与 checks 分别核对原生范围、容量、输入检查和切口。被拒绝的参数保持原索引。空操作与等值替换可以复用原树。字符串相等、换行归一化和代理对谓词按 Qt 正常值语义解释。

- [Rank.v](Rank.v) 和 [FenceLookup.v](FenceLookup.v) 核验 AVL 高度、按序查找与剪枝。计入失败回溯，查询至多访问 4h + 3 个节点，单个已分词操作符的摘要变更至多 h 层。令 N 为全文长度，源码行数至多 N + 1，外部叶数至多 N + 2，故 2^⌊h/2⌋ ≤ N + 2。节点合并使用固定数量的宽度比较。
- [rank.py](rank.py) 核对 RankTree::pull 的字段和子树顺序，从 modify、firstMatching 的 Clang 语法树生成相对下标换算、边界检查、剪枝分支及开销。对给定宽度和类型，每个值投影为是否能配对。[NativeRank.v](NativeRank.v) 的 ordered_lookup 将返回值与不剪枝的顺序扫描对照，update_relative 把相对下标更新对应到绝对行号。exact_work 证明从任意逐节点平衡的已建树开始，单点更新后立即查询的实际摘要重算次数和访问次数上界。比较宽度前读取一整行的成本不属于已分词操作符的查询。
- [avl.py](avl.py) 识别独占子树的移动、旋转、建树、分裂和拼接语句。生成的 TreeProgram 将每个节点投影为原始身份和配对资格。[BuildTree.v](BuildTree.v) 从任意行数和输入流证明建树的顺序、数量及平衡性。[Balance.v](Balance.v) 和 [Bridge.v](Bridge.v) 证明单旋、双旋、取末节点与拼接不会移动任何行在中序序列中的相对位置。给定高度差，bridge 至多调用自身及基例共 1 + |h₁ − h₂| 次。
- [Partitions.v](Partitions.v) 对路径上的每次拼接都计费。把拼接的高度差转移到返回的两棵子树高度上，得到分裂至多 5h + 1 次分裂与桥接调用。[RankSplice.v](RankSplice.v) 的 splice_correct 组合两次分裂和两次合并，精确给出保留和移出区间。indexed_calls 允许任意有限的建树后操作序列。计数针对索引结构，移动智能指针按常数时间计，未把回收 k 个删除节点或输出 k 行误计为对数工作。
- [RowIntervals.v](RowIntervals.v) 从任意字符串推导跨行替换的区间。[rowedit.py](rowedit.py) 核对 SemanticLines::replace 的保留端点、分行和单行更新分支。[RetainedRows.v](RetainedRows.v) 验证空行、单独一个换行、左右同时保留及单行快速路径。[SourceRows.v](SourceRows.v) 的 first_closer_after_call 连接带符号选区、实际写入原语、旧行索引和新字符串。对任意起始行，查到的闭符之前没有更早的合格闭符。无结果时，余下部分确实没有匹配。

### 输入法提交和预编辑

输入法指定的偏移以移除原选区后的插入点为原点。删除选区和相对替换可能横跨一段既有内容，甚至横跨一段拼写不同但显示相同的源码。合并通知只能描述受影响的外接区间。两个切口不相邻时，InputRange 在同一个私有根中依次应用这两个切口，保留中间的原有片段。

- [ime.py](ime.py) 从 [inputmethod.h](../src/document/inputmethod.h) 读取带符号的判断和位置计算，提取边界和分离条件。它同时核对选区挂起与恢复、正文及源码的范围绑定、实际取值起点和两次替换后的发布顺序。光标来自实际编辑器，预编辑开启后按原选区解释命令。
- [InputMethod.v](InputMethod.v) 的 admissible 证明输入范围和剩余容量的充分必要条件。left_grants、right_grants 和 crossed_grants 分别验证替换位于选区左侧、右侧和跨越选区时的原文保留。projected 与 exact_capture 核验连续写入及分离写入的结果和捕获长度。ime_refines 把实际计划接入字符串编辑规约。
- [InputStream.v](InputStream.v) 的 exactly_once、no_resplit 和 seam 核对提交字符串的有序分段。每一步都允许重新观察公式、代码和前缀状态。没有单元丢失或重复交付，代理对和 CRLF 不会被切开。preedit_invariant 验证屏幕上的单点光标不会改变逻辑选区的方向。分段定理针对目标仍存活、投递能完成的操作，未把失效后的新文档当作原来的目标。
- [IMEFrame.v](IMEFrame.v) 分开核验无效参数、纯预编辑、提交和历史往返。commit_screen 将线性替换接入直接更新和屏幕差异覆盖的证明。源码显示通知必须同时有预编辑来源和相同的原行。相同文本的主动覆盖仍改变片段归属。

这里的字符串输入是 Qt 交付的逻辑单元。自动转换和输入法分段分别验证。分段无损本身不能证明每一种快捷操作都实现了正确的格式。非线性表格选区、输入法属性、嵌套视图的实际事件投递，以及 Qt 返回的图形与光标位置仍需要独立核验。

### 正文自动转换

[Delimiter.v](Delimiter.v) 核对识别器提出的命令。[CodeExit.v](CodeExit.v) 的 command_iff 从字符串、行列和按键历史计算围栏归属与退出条件。[RunBound.v](RunBound.v) 对连续输入次数归纳，验证计数器与实际反引号序列的等价和单次转换上界。Clang 提取命令分支、核对原文宽度绑定与消费顺序。源码扫描与 Qt 段落的定位、容器内的归属、嵌套通知和所有临时状态的对应尚未全部接通。

[FormulaDraft.v](FormulaDraft.v) 的 successful_write 与 lost_once 针对任意修改序列验证原目标的保留、移动和失效。坐标为编辑视图逻辑单元。exact_display 针对提交前尚未裁剪空白的草稿副本。它不证明 TeX 排版或 Qt 回调一定提供了完整通知。

[BlankOwner.v](BlankOwner.v) 说明零可见增量仍可拥有一次非空的源码插入。zero_visual_delta 验证逆操作，structural_frame 核对该原文插入对应的渲染模型与损伤区域。原生段落提供的实际位置及其序列化内容仍由绑定和解析器确定。

[Automatic.v](Automatic.v) 检查转换的几项独立条件。arbitrary_spelling 说明连续写出的文字转义能按原顺序读回。consume_span 和 end_is_caret 要求暂存符号确实属于当前输入，移到行尾的操作不得越过右侧文字。exact_history 针对暂存期间的编辑、离开和更换文档事件验证旧历史何时仍可用。block_preserves_right 与 emphasis_scope 验证删除行前缀或成对标记的实际顺序，连同撤销前的文字和剩余格式范围。paragraph_inverse 核对结构分隔和可编辑空段的计数。

[automatic.py](automatic.py) 核对编辑器的提前退出、标记与历史一起失效、消耗符号、代码块转换以及游标映射的转义分支。它从强调转换的光标操作提取两个删除区间。MarkupProgram 从 [markupkernel.h](../src/document/markupkernel.h) 提取边界判定。证明的文本切口使用正文逻辑坐标。完整的触发语法识别、Qt 样式合并、每一种原文映射以及暂态事件如何进入模型仍需核验。

[TokenEdges.v](TokenEdges.v) 的 narrower 要求输入的单元有完整拼写区间。当未编辑的左邻取拼写末端、右邻取拼写开端时，授权只能收窄。intact 验证两侧完整拼写均保留。普通字符不占用额外索引。转义和实体的起止位置在读到该词法单元时记录，查找按源码坐标进行。

### 源码窗口的直接失效

[resident.py](resident.py) 在 Editor 的内容变更通知里核对先更新行索引、再标记缓存失效的顺序。还核对窗口首次填充、缓存为空时的撤销、绘制后的发布检查和过期时的退出。SyntaxProgram 从 BlockRange 的判定和缓存版本推进分支生成。插入或删除使行号移动时，失效范围延伸到所有可能的旧行号。它只遍历已缓存的槽位。通知内立即读取不依赖稍后的行数变化事件。

[ResidentSyntax.v](ResidentSyntax.v) 的 change_covered 从任意前缀、被替换行、新行、后缀推导行号上的内容变化必被覆盖。immediate 证明在前后各一行的依赖范围内，复用时整组三行一致，否则采用新计算结果。跨更远范围的依赖需要上游报告。late 核验版本计数回绕后仍不能接受失效请求。这里没有假定每一类 Markdown 的远距离依赖都已检出，也没有把缓存失效当成像素已经写入。

### 任意源码替换后的围栏窗口

- [prefix.py](prefix.py) 读取 SemanticLines 的 advance 和 prefixState，生成 PrefixProgram。提取时还核对一行怎样生成词法标记、两类标记的宽度摘要、相对行号的存取、窗口裁剪和逐行访问的顺序。[Prefix.v](Prefix.v) 证明同一标记下可保留哪些缓存，何时可跨宽度共享第一个闭符的出口，以及一次查询填回缓存后仍满足的条件。未知出口和已经确定没有活动开符是两个不同的值。
- [PrefixPath.v](PrefixPath.v) 的 prefix_ok 对任意合法缓存状态、任意前缀和入口，比较子树跳转与逐行执行的结果。point_ok 从替换行的标记推出祖先是否可以保留缓存。重算时每个节点只尝试空入口和两类首个裸标记，各读取至多两个子节点，不递归求缺失答案。
- [PrefixSplice.v](PrefixSplice.v) 的 source_prefix 把同一份原始选区、输入串、单行替换、区间拼接和入口查询串起来。区间拼接用出现序号区分相同文本，证明时用树形和原行重建一个规范观察值。程序没有第二套序号和重建遍历。observational 证明同一行序列上任意两份正确缓存可互换。旋转后的物理对象和内存生命周期仍需在实现侧验证。
- [PrefixWindow.v](PrefixWindow.v) 的 after_edits 以任意 LF 逻辑源码及自适应替换序列为输入。对每个有符号窗口，比较树的裁剪、入口及顺序访问与从最终字符串独立计算的行列表。每项核对行号、角色、开符和归属，包含闭符自身。身份函数取当前各行的标识，标识的分配和回收另计。语义窗口是渲染的输入之一，该定理不覆盖最终屏幕像素。

已给定开符的配对查找有独立的对数上界。从任意行恢复词法入口时，若子树已能回答所有入口，prefix_logarithmic 给出至多 2h + 1 次访问。hot_update 给出维持该条件的充分条件。混合宽度跳过首个裸标记且精确缓存未命中时，结果仍由 prefix_ok 保证，访问量还没有无条件的对数上界。Qt 坐标到源码的完整投影、重新绑定正文对象以及带容器的 Markdown 识别尚未全部接入。

重排代码与原文写回的边界见 [commands.py](commands.py) 的 fence_scope 与 projection。已核对读取候选标记、扩展两侧解析窗口、使用原选区发布、先锚点后活动端点设置选区等调用。延迟回调触发之前的撤销会先完成这一编辑的结构投影。原始字符到显示字符的所有映射、表格结构重建以及 Qt 事件投递和光标移动的完整实现仍须独立核验。

## 正文写回的精化范围

正文优先沿用输入时已经确定的原文写入记录。需要从当前 Qt 内容导出时，[EditedBlocks](../src/editor/editedblocks.h) 用旧位置与现位置共同确定范围，同一张表或同一段内的多个间隙只选一次。块外分隔符不交给导出器。局部拼写压缩只有在读回并重新导出与当前块导出一致时才使用。未建立对应的范围、带独立格式授权的操作、表格结构命令和旧式位置记录仍有单独的处理路径。

| 实现和证明 | 已核验的结论 | 仍需衔接的输入 |
| --- | --- | --- |
| [editedblocks.py](editedblocks.py) 和 [EditedBlocks.v](EditedBlocks.v) | 对任意有序范围和任意导出结果，成功冻结的长度、原文保留区间和替换列表符合原文切分。每个范围外的 UTF-16 单元都有保序的对应位置。文档、修订或原文快照失效时不能返回成功。 | 从实际 Qt 通知到正确的块边界、块内格式的读写往返、混合行尾的最终字节对应。 |
| [writeexec.py](writeexec.py)、[WriteStage.v](WriteStage.v) 和 [WriteCommit.v](WriteCommit.v) | 对任意候选串与提示，成功的 stage 和 stageMapped 生成相同的构造器输出和私有树。applyText 在长度、编码和版本检查成功时投影新旧串。commit 分别读取入口和交换时的版本，过期时保留当时的活动版本。 | 私有树最初与原文一致，执行中对宿主、引用、编码回调和实际树的解释仍有前提。 |
| [BlockCommit.v](BlockCommit.v) | committed_owner 将冻结、拼接、stage 和提交串联起来。初始原文与树一致且没有旧式位置标记时，一次成功提交的内容等于按原文位置插入各块导出值的结果。成功还要求两次读取的版本均有效。 | 已识别的块区间和导出值是模型的起点。该定理不保证任意有效 Qt 编辑必定能在这条路径上成功。 |
| [OwnerRewrite.v](OwnerRewrite.v) | 给定任意元数据替换序列，用原生构造器检查区间与切口。成功时对私有树去除公共前后缀后的更新与原文写入一致，失败时保留原候选。 | 尚未从 Qt 正则、JSON 校验及每个字段的位置继承推出实际的替换序列。 |
| [FenceEntry.v](FenceEntry.v) 和 [PasteInput.v](PasteInput.v) | 空围栏可以在输入正文前发布。核对分段回执与临时后缀的切口。在外部 HTML 与纯文本的选择分支，已识别的表格优先于纯文本，显式纯文本模式除外。 | Qt 实际产生的回执、HTML 识别、私有剪贴板格式及所有对象的导入结果。 |

这些结论区分输入字符串、原文范围、存储拼接和 Qt 对象。块导出内容作为任意值参与范围证明，因此该证明本身不能判断导出器是否漏字或产生了错误的标记。

## 从编辑回执到提交

[receiptplan.py](receiptplan.py) 通过 Clang 读取 `BodyOwners::lineAt/frame/frameEnd` 和 `EditedBlocks::Block::contains/replacement/resolve/plan`。生成的 ReceiptProgram 从保留段序列计算两侧间隙，检查旧文档、现文档中的覆盖和原文顺序。它先尝试整段替换为表格，再尝试按已有段落、代码块或表格定位。没有改动的间隙不触发导出。带独立格式记录的输入留给其他路径。

- [ReceiptSelection.v](ReceiptSelection.v) 的 `replacement_iff` 给出整段替换为表格的充要条件，授权取自旧段的原文区间。即使 Qt 消耗了前一个显示换行，也不能凭这个换行取得前一段的原文。`plan_provenance` 证明每项授权都来自实际变化的间隙。`covers_all` 证明成功的计划覆盖所有变化，允许多个间隙合用一个块。`no_input_no_plan` 排除没有差异时的重导出。
- [ReceiptPublication.v](ReceiptPublication.v) 从冻结结果的保留段计算 rawGrants 和 rawDeltas。`derived_does_not_guess` 证明本路径的结果与备用差异算法无关。[ReceiptAuthority.v](ReceiptAuthority.v) 的 `keep_occurrences` 从旧行、围栏和表格索引限定可能触及的区间，证明其余 UTF-16 单元均按原次序保留，即使原字符相同也不会合并位置。这个范围上界可以大于实际写入区间。
- [ReceiptProgress.v](ReceiptProgress.v) 的 `admitted_edit` 从计划的区间次序和容量条件推出冻结成功。对有保留内容分隔的改动，在切口合法、各次树替换可容纳且两次版本检查均有效的前提下，最终结果是按位置写入的目标串。[FramePublication.v](FramePublication.v) 的 `replace_with_frames` 还去掉了预先存在成功计划的前提。对一个完整段落被一个或多个表格替代的输入，直接从两侧保留段、旧行匹配和 Qt 帧边界推出最终内容为原前缀、导出值、原后缀的拼接。

这些定理针对普通正文块冻结路径，排除了需联动改写旧式位置记录的原文。宿主提供的行索引应满足 lower_bound 的分区条件，帧索引、保留段查找、Qt 读取结果和连续代码块的端点仍是观察边界。规划器用自然数表示已经有效的容器位置，缺失值通过选项表示。Clang 读取器核对部分控制流并按模板翻译，尚无 C++ 语言语义到翻译器的可信性证明。导出回调可返回任意字符串，因而这些结论不能保证块内文字和格式的读写往返。撤销、直接记录写回与兜底保存也没有自动取得这份保证。

## 反例对应的写入与恢复条件

下列定理与 GUI 的验证分开。原文区间以 UTF-16 单元计，显示行号不授予源码权限。下列文件通过 [authoring.py](authoring.py)、[receiptplan.py](receiptplan.py)、[history_entry.py](history_entry.py) 和 [blockexit.py](blockexit.py) 读取生产实现中的分支、字段和返回值。

### 围栏退出和历史

退出围栏有时需要插入一个只供光标停留的空段。它没有原文，下一条命令却可能在包含它的坐标系下记录。若把该命令之前的片段直接套到多一行的文档上，恢复区间可能落在相邻的分隔线或代码块内。

[StopReplay.v](StopReplay.v) 记录片段要求的停留位置和恢复后的位置，缺席与位置零有不同表示。构造逆命令时交换这两个字段。preflight_safe 验证回调后的实际位置，cannot_cross_wrong_rows 排除在错误位置消耗栈顶。release_then_restore 验证去除临时换行后按原下标恢复片段，左右文本任意。undo_redo_stacks 给出回调可用时的正向多步结论。arbitrary_callbacks 不假设回调一定可用，在两次等长、成功的正反向回放中证明位置记录的两栈复原。旧的 pageTrace 和 stepGate 只用于准备完成、位置已匹配的分支。准备失败和位置不符分别由 pageAttempt 和 checkedGate 处理。

上述结果没有将 Qt 片段的完整格式、会话持久化或任意异步重入简化为已证明的栈操作。实际光标移动、插入与删除能否为每一个状态产生所需位置，仍依赖宿主。自动分隔符的待定命令与历史一起保存临时位置，关闭后进入另一段落时不再沿用上一个开启命令的输入状态。

### 跨段与隐藏原文

[SplitOwnership.v](SplitOwnership.v) 的 split_scan 刻画遍历停止的第一行。新增行必须位于同一输入的终点以内且属于正文。split_grant 验证跨行时仍使用同一旧段的完整边界。该结论与 ReceiptAuthority 的原文范围上界同时成立。hidden_cut 允许已有左分隔恰好结束于隐藏记录之前，insert_before_hidden 证明在这个位置插入不删除右侧原文。final_blank 在已扫描到额外尾换行的分支验证真正的末尾输入只替换最后一个换行。尚未据此证明任意外部 Markdown 的全部隐藏记录都能被索引正确识别。

### 链接文字

[LinkLabel.v](LinkLabel.v) 使用从 [LinkText::encode](../src/document/linktext.h) 取得的逐字符输出。独立读取器从左向右读十进制字符引用，不把解出的字面字符重新放回词法分析。atomic_label 允许任意后缀，label_is_not_structure 排除裸露的左右方括号、竖线和反斜杠。link_round_trip 在没有期望长度的条件下恢复整个文字并停在真正的闭括号。嵌入式和带样式的链接保留这条编码路径，标题、目标、代码片段和装饰标记有各自的生成步骤。定理只针对该文字通道，实际 MD4C、Qt、URL 和样式的组合仍须另行核对。

[ReadableLabel.v](ReadableLabel.v) 的 `transparent` 刻画原样输出的充要条件。整篇、局部和表格中的普通标签共用同一逐字符编码。外层方括号和字面波浪号不再依赖“全文没有引用定义”的猜测。`in_any_scope` 在任意引用环境中恢复标签、目标和标题。

## 局部片段、历史与已保存版本

[fragment.py](fragment.py) 从 UndoHistory::State 的 range、capture、fragment 和 restore、UndoHistory::step 的逆操作构造，以及 Editor 绑定的 restored 回调中提取局部路径。此处处理根框架内、非列表、非表格、未换出的普通文本片段。证明确认选区的来源和末端计算、要交换的段落数、首段恢复的属性来源，以及目标版本与实际写入间的关系。定理没有把外部给定的目标片段作为输入。

[FragmentState.v](FragmentState.v) 将每个段落表示成一个带格式的头和任意多个带属性的 UTF-16 单元。头部保留段落格式和块初始字符格式。首段在逻辑序列中也有一个头，Qt 游标坐标对应其后的切口。因此，只有一个空段的选区可以没有任何文字，却仍须恢复这个头。这里将完整格式值作为不透明标识，同一文档内的对象索引不作为跨文档身份。

- [FragmentRange.v](FragmentRange.v) 的 rank_window 从首段排名和段数导出两个 UTF-16 端点。captured_fragment 和 restore_fragment 证明空首段、空末段、重复文字和段落数变化都不会把相邻段落带入片段。
- [FragmentReplay.v](FragmentReplay.v) 的 no_format_collapse 证明该编码可唯一解回原段落及属性。paired_round_trip 将恢复出的实际序列解码后交给反向步骤，证明正文、格式、原文版本、来源和临时位置恢复。锚点和光标分别限界，合法端点的方向由 [HistorySelection](HistorySelection.v) 保留。
- [FragmentLiteral.v](FragmentLiteral.v) 验证撤销自动转换时只合并 Escaped 属性。成对标记要求两端宽度相同且非零，单边命令用零宽度参数代表整个标记范围。偏移不合法和没有标记的路径不执行相应合并。
- [FragmentCalls.v](FragmentCalls.v) 直接接受由 NativeEntries 生成的实参类型。capture_restore 将快照句柄的内容绑定到上一次捕获的结果。selected_stack 从实际方向参数决定历史栈的角色。解释器返回 None 表示当前模型没有覆盖该调用。
- [FragmentCommit.v](FragmentCommit.v) 把活动的已保存版本回调与 Edit::restore 连接。callback_exact 表明在缓冲区身份可靠的前提下，反向同步草稿的快捷路径只会复用内容和缓存相同的版本。dirty_iff 给出需要写入时因任一票据过期而保持未保存的条件。saved_fragment_commit 证明新鲜票据下，最终正文片段、目标源码和缓存对应同一历史端点，原始行尾基准留在宿主文档。

**精化边界**　这里的 Qt 接口模型假定稳定布局下按段号查找、选区提取和插入保留选区内的字符及属性，首段头按上述接口单独恢复。范围和段数已经过上游校验，整数运算在 Qt 可表示范围内。当前步骤采用单个局部区域、无几何操作和无栈裁剪的分支。完整的片段停放与复原、任意回调干预、通知发出后的副作用，以及原始字节编码仍需另行衔接。真实 Qt 上的往返检查只能验证有限输入。

## 表格与内嵌对象的历史端点

[tablehistory.py](tablehistory.py) 从 Clang 语法树生成 TableHistoryProgram。[TableState.v](TableState.v) 区分文档内的对象编号、表格位置、单元格属性和正文。[FragmentState.v](FragmentState.v) 把框架开闭和单元格交界保存在段首，把图片、公式和自定义数据保存在对象字符上。同一替代字符可以有不同的载荷。

| C++ 路径 | 命题及适用范围 |
| --- | --- |
| EditHistory::normalizeExtent、extent、sameCellFormat、sameGroup 和 UndoHistory::record | [FrameRoute.v](FrameRoute.v) 在两个起点都是表格内非列表段落时验证相邻单元格的裁剪条件。contained_route 推出两个范围均在单元格内，坐标、跨度和逻辑属性相符。跨过末端或框架、行列不符时，crossing_requires_document 得到负段号路径。 |
| EditHistory::extent、closedRun 的正文分支 | [RootRoute.v](RootRoute.v) 在规范化后以非列表正文开头的有效连续段上验证两次尝试。只要任一侧包含子框架，初次截取和重试都会拒绝局部替换。all_objects 给出含占位符时重试所允许的每个字符格式。此处以包含末端的段为最后一项，重试资格和组匹配任取。 |
| State::ownsInitial、capture 和 restore | [CellReplay.v](CellReplay.v) 证明第一段保留活动单元格起始标记，格内后续段落恢复保存的段首格式。cell_roundtrip 需要起始标记一致。all_table_heads_is_wrong 说明将保护扩大到格内全部段落时为何丢失格式。 |
| State::range、capture、park、fragment、restore 和 UndoHistory::step | [WholeReplay.v](WholeReplay.v) 证明负段号选取整篇，首段头单独复原，反向命令交换段数。whole_roundtrip 对任意非空段序列证明双向回放，按 C++ 规则独立恢复选区两端。payload_unique 排除仅按字符和外观合并对象。保留驻留片段的定理覆盖含子框架或对象的分支。 |
| GridTarget::resolve、State::shape、GridState 构造与 restorePadding、restore | [GridHistory.v](GridHistory.v) 验证目标、几何逆操作和逐列扫描。行高只修改上、下内边距，区别属性缺席和零，保留宿主编号、正文和其余属性。反向恢复要求表格形状与合并单元格归属仍匹配。 |
| 原生调用及保存回调 | [TableCalls.v](TableCalls.v) 使用 NativeEntries 生成的参数类型。record_capture_restore 从原始通知和两个端点计算捕获参数，绑定保存的句柄后证明完整恢复。geometry_calls 连接目标解析和双向几何操作。step_commit 用方向选择两栈，在缓冲区一致、版本有效和两个票据均新鲜时证明恢复的正文与提交的源版本来自同一端点。 |

以上结论以 Qt 的段位置、格式和选区观察值为边界。假设框架标记和格式载荷经过 Qt 片段复制后保真，逻辑属性键完整，整数在宿主表示范围内。记录路径取普通新命令，回放从预检成功处开始。列表、合并和分散命令的后续结论及限制见下文。

## 表后段落的删除、写回与重读

[framebreak.py](framebreak.py) 提取 WritingPage::eraseBlankBoundary、Editor::writeBreaks、SourceFormat::transform、Markdown::read 与 endOwner 的相关分支。[BreakOwnership.v](BreakOwnership.v) 在可编辑长度、相邻块类别、字符判断和原文位置已知时给出以下结论。

- deletion_safe 与 terminal_protected 排除框架标记和不可编辑的文末哨兵。frame_progress 和 from_next_block 证明实际的分隔符能被删掉。
- retains_blank 约束仍需保留空段的情况。erase_and_reopen 对任意正数个换行和非空单行续接标记证明，消去对应空段后能写出唯一的续接行，保持两侧内容并重新命中读取条件。delete_reopen 同时排除把下一个表格或文末作为可合并正文。
- split_grants 用 NativeEdit 的合法批次证明分隔符和后续段落可分开提交，中间的隐藏定义逐个代码单元保留。定位两个原文范围、Qt 通知与组合输入之间的所有对应关系，以及磁盘编码到 Qt 重建仍有独立证明义务。

视图切换时的光标可见性使用真实窗口的切换当帧、绘制后与稳定后观察值。Rocq 的逻辑帧相等尚不涵盖 Qt 实际像素坐标。

## 跨列表、合并与分散片段的历史精化

### 两种不同的检查

只检查「撤销后再重做回到当前状态」有一个盲点。若捕获时漏掉了一项属性，后续两次回放都可以使用同一个错误端点。[TraceHistory.v](TraceHistory.v) 另外维护只存在于证明中的完整快照历史。每条新命令把编辑前的整个值存入参考栈。紧邻的合并输入保留此前的端点。参考撤销、重做只交换整份快照，完全不读取生产片段的偏移和载荷。

[HistoryRequests.v](HistoryRequests.v) 的请求只含原始排名、消耗的段数与新增载荷。exact_plan 对所有通过边界检查的请求导出两个端点和间隔。request_matches 将从右向左的替换与独立的从左向右拼接相对照。请求规范不接收旧片段、预期输出或逆命令。

实际模型用有序片段栈，按原始排名从后向前应用编辑，先在未改动的当前文档中捕获所有逆片段，再按保存时的排名从前向后恢复。每次移动只消耗一个栈项。失败分支和成功分支分别验证。cold_trace 对从空栈开始的任意有限事件序列证明当前文档相等，两个方向的每一级历史都能恢复对应的完整端点。事件包括新分散命令、单段输入合并、双向移动及拒绝、历史容量调整和重置。容量为零时允许目标方向不保留逆命令。

行的类型是任意的。它可以包含完整段落属性、列表成员、格式区间、表格开闭标记、公式源、图片元数据、来源位置或其他值，不需要按显示文字、相等散列或对象占位符识别位置。每个执行过的前缀也是有限序列，因而能分别检查。[SeriesPublication.v](SeriesPublication.v) 的 every_observation 对任意整份文档的观察函数给出相等性。这项参数化结果需要具体实现把有关信息都交给该模型。被 C++ 入口漏掉的字段不能从量词中自动恢复。

### 函数到命题

[series.py](series.py) 和 [refhistory.py](refhistory.py) 读取 Clang 语法树。SeriesProgram 的位置、宽度、合并条件、保留区间与回放方向来自这些分支。[SeriesCalls.v](SeriesCalls.v) 的实参类型取自 NativeEntries。调用时的文档和状态通过对应类型的句柄取得。外部查找失败或落在未解释分支时返回 None。

| C++ 函数 | 已验证的结论 |
| --- | --- |
| EditHistory::inlineRuns、extent、closedRun，State::canReplace | 完整列表与借用列表共用对象所有权判断。外部索引及非图片的有主对象不能进入自足的文本运行。closed_guard 从实际区间的检查反推列表无外部成员。局部列表需要被替换的每一行仍在同一宿主内。 |
| State::capture、restore，UndoHistory::projection | [ListReplay.v](ListReplay.v) 的 projection_owner 从编辑前的左右互补区间决定列表归属。restored_members 区分完整重建与借用宿主，后者要求逻辑宿主持续有效。retain_styles 验证嵌套列表返回父列表时按创建映射取回格式。capture_restore 用实际参数连接两次句柄读取。issued 和 actual_snapshot 从文档和段数生成保存值。等宽、等长及单项列表同样需要检查所有权。 |
| UndoHistory::record，State::continues | merge_iff 和 retained_command 推导普通局部合并所需的同一排名、两侧单行、相同闭合模式以及无附加命令等条件。coalesce 保留最早的内容和末次改动后的实时内容。新分支清空重做方向。 |
| foldProjection、foldDefinition、foldDependents、swapFragment | fold_from_call 对扩展区间包含前一输入的分支验证临时文档的相对排名及重新捕获。[SeriesProjection.v](SeriesProjection.v) 的 widened_projection 验证两端不受影响的部分。原有 RefHistory.registration 验证中间排名到原排名的转换，retained_head 验证更早的分散片段不会交换命令元数据。 |
| StepRanges::record、replay | [MergedRanges.v](MergedRanges.v) 的 coalesced 验证任意多次有合法回执的替换仍保留原始出现位置的值。both_directions 在按序、如实描述幸存区的运行表上，证明两个方向都从目标读取各自的缺口，保留未变区间。call_preserves、replay_bound 约束原生实参。 |
| UndoHistory::step，EditHistory::transfer | [SparseReplay.v](SparseReplay.v) 的 reconstruct 从任意通过范围预检的命令反推分解，调用者无需提供「正确分段」。every_accepted 同时给出未变间隔、恢复内容和反向捕获。successful_inverse 在反向宿主仍可用时证明逆向回放。failure 和 forward 检查实际方向、目标栈容量和整批拒绝。 |
| 已序列化的 restored 回调 | SeriesPublication.commit_exact 在两个端点已有正文、原文根和来源的耦合关系时，证明回放和逆命令保持这种关系，且新鲜票据下提交对应根。stale_keeps_dirty 验证缓存或正文不同时，过期票据不能把失败标成干净状态。 |

### 仍需具体证明的边界

- 事件序列覆盖上述机器的全部转移。还需对各个 Qt 命令证明实际通知生成了正确的编辑范围和完整载荷，包括所有跨视图组合输入、预编辑、选择方向和回调重入。把某种输入写成一个抽象替换本身不能证明它的 C++ 实现正确。
- 列表格式使用逻辑对象键。Qt 的文档内分配、片段复制、字符属性和对象资源保持性仍是接口契约。分散窗口要求原始段数有效、按序、不交叠，且不能把同一个需重建的列表切成几个借用范围。几何、负段号的整篇和外部重载分别见各自的证明。
- 保留表的逐点语义与合法运行表的双向回放分别验证。仍需把所有来源树重平衡、Qt 通知合并与运行表枚举统一精化。文件编码、实际外部资源、临时文件映射和并发修改不能仅由逻辑行相等推出。

## Qt 通知、区间与实际载荷

正文和源码在投影前只准备候选。普通输入先根据实际通知生成回执，确认候选与实际回执的前后坐标、原根、作用代次、目的地、长度和 UTF-16 内容一致，且没有附加改动时，才可复用候选中的编码。未发通知时，作用域退出直接丢弃候选。首次通知不匹配也会消耗本次机会。输入法保留区、布局损伤及同一条通知中的其他实际改动分别处理。保存端没有为这种情况增设拒绝分支。

| 生产路径 | 形式化检查 |
| --- | --- |
| EditHistory::textUnit、textUnits、captureUnits、captureSelection | [qtnotice.py](qtnotice.py) 读取两个 captureUnits 重载、块内批量和逐字符读取、跨段标记及末尾哨兵边界。[QtSlices.v](QtSlices.v) 的 scan_exact 和 bounded_equals_bulk 将分块循环与整篇规范化后的任意合法切片比较，no_terminal 排除越过文末的请求。 |
| InputRange::recordNotification、record、retained | [NotificationFrame.v](NotificationFrame.v) 组合 nativeExtent、裁剪后两侧见证和实际读取。在没有额外改动的分支，real_capture 从原通知外部不变和两侧比较导出写入值。无需假定裁掉的区域因为等长而没有变化。 |
| InputRange::changedRuns、OriginRuns::replace | [QtCollateral.v](QtCollateral.v) 在相同位置比较两侧的原始值和实际值，把连续差异合成区间。exact_segments 验证保留单元的归属，apply_exact 验证按序应用，all_three 同时覆盖左右附加变化和中间变长替换。no_extra 排除了把同长度的不同载荷当成未编辑。 |
| InputMethod::Plan、bindCommit 及两处分离替换 | [QtComposition.v](QtComposition.v) 的 left_replacement 和 right_replacement 从两种顺序的选区和替换位置推导保留长度。两次真正的切口仍按先删除选区再相对替换执行，中间相同的单元保留来源，额外发生的等长修改按各自位置记录。 |
| Edit::applyText、UndoHistory::projectInput、recordInput、ProjectionInput::matches | [QtDelivery.v](QtDelivery.v) 的 accepted_exact、arbitrary_signals 和 same_length_is_insufficient 检查候选只可使用一次，且候选不能替换实际载荷。PlannedInput 中的 candidateText 只表示候选文字。仅通过 acknowledges 的形状检查不足以发布该值。 |
| 有类型的 Qt 调用与序列 | [QtCalls.v](QtCalls.v) 的 capture_value、from_notice、check_from_handles 使用 NativeEntries 的实际签名。every_prefix 对普通文字路径的每个成功有限通知序列证明重建出的当前文本等于所观察的 Qt 文档。每一步的旧根来自上一步的结果。 |

**边界**　Qt 必须如实报告通知区间以外的前后缀，获取的块和原始单元必须来自相应文档，读取时镜像仍对应上一步。有限序列定理处理已进入普通路径的线性通知，分离输入法和候选复用分别有独立命题。当前仍需把程序化编辑、信号重入、受限位置之外的结构变动、富对象属性通知以及文件系统的失败与重试统一到相同的端到端推导中。相同对象占位符不能证明图片或公式的属性相同。完整快照与回放的属性检查见历史章节，实际 Qt 窗口结果是独立的运行证据。

## 尚未闭合的证明义务

arbitrary_function 的函数类型为 Args → program，Args 可任取。program 可以按读取结果动态选择后续指令。尚未建立所有 C++ 入口到 program 的逐函数翻译。编译器清单、原生模板结构检查和 Rocq 定理分别报告，不能互相代替。ghostDirty 和 ghostWritten 是证明时用来记录义务的变量。未清空损伤时只证明义务延续。每次实际对外发布前这些义务都已履行，仍须由具体窗口系统与发布路径共同保证。

目前的正向证明不等于全部 C++ 函数都已形式化。仍需把格式、表格、公式等 GUI 函数的实际参数到源码授权的转换，来源树与写回的所有分支，Qt 历史端点和异步对象生命周期逐一细化到上述机器。输入范围的证明不预设已经有一份正确补丁，但命中测试、对象身份和实际编解码器尚未全部接入。

在渲染侧，当前观察量是各位置的有序绘制指令。需要进一步验证真实字形、字体回退、对象墨迹边界、缓存身份以及终端光栅化与这些指令的一致性。任意合法回调顺序不意味着操作系统会在有限时间内执行所有任务。模型分别证明过期事件的安全性和有覆盖条件时的完成性。CTest 对实际窗口后备缓冲区的检查属于运行证据，不替代以上证明。
