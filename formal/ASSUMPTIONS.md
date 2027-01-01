# 写入证明的假设与核验

报告入口是 [IntentTrace.from_open](IntentTrace.v)，经 [OwnerView.from_open](OwnerView.v) 将规范域的解码器代入 [TransferClosure.from_open](TransferClosure.v)。后者在同一条版本轨迹上检查打开、修改、复制、粘贴、显示变化和历史转移。核对成功时，给出每一步前后的已提交原文与带类型观察的对应关系。发现分歧时，定位到首个不符的版本。**操作域由 [Step](SessionHistory.v) 定义**。还没有从所有 C++ 入口推出每个原生调用都在这个域内。

## 操作声明

[IntentTape](IntentTape.v) 在每个段落头保存结构属性，在每个字符上附带归属和样式信息。文档首段落头不计入 Qt 可选文字位置。`Erase` 只能删除有向端点之间的单位，`Insert` 携带明确的新单位，`Reclassify` 明确指定改变归属的位置，`SetFrame` 改变表格属性序列。复合声明按先后顺序解释，各步位置属于上一步产生的版本。

[IntentTrace](IntentTrace.v) 的输入包含按动作序号提供的声明。`DeleteRange` 读取原生 `WritingPage::eraseText` 实参中的端点与复杂选区标志。`Paste` 要求预先声明的原文端点、规范片段和两端分隔与实际 `publishSlice` 一致。历史目标由旧历史栈产生，纯显示动作使用原有版本。`Effect` 表示效果不能从声明推出，`Surface` 表示现场与重读不符，`Outside` 表示动作无法投影。最后一种在 `Steps` 范围内被排除。判定只用于形式化审查，不在保存路径中运行。

**剩余前提**　声明必须在操作之前确定并绑定同一文档、修订和命令。尚未从所有 Qt 调用自动生成这些声明，也未证明外部调用者无法事后提供过宽的 `Write`。真实操作未必都进入 `eraseText`。对于原生控件直接合并段落的路径，仍须在入口约束其权限。新定理可以判别反例，不能据此断言所有实机操作都不会出现反例。

## 规范域的边界

- [OwnerSurface.reader](OwnerSurface.v) 只从同一原文生成行顺序、代码归属、语言、文字、公式和图片内容。它按段落序号建立格式索引，外部主题提供样式编号和装饰属性。对每个已接纳版本，`agrees` 的整篇结论适用于可由 [InlineOwners.wire](InlineOwners.v) 生成的原文。`Different` 分支给出最早分歧，未证明所有真实 Qt 观察都能通过核对。
- [OwnerView.insertion](OwnerView.v) 在非空规范片段插入时由未改两侧的条件推出整篇往返。需确认写入的是该片段且两侧满足 [leftEdge 和 rightEdge](OwnerPublication.v)。没有要求调用者先给出写回后的整篇相等式。普通跨区修改、历史恢复、表格和列表仍有各自的入口条件。
- [OwnerSpacing](OwnerSpacing.v) 对下一块之前的额外空段落计数。终端空段与表格隐含出口仍需结合实际容器规则。代码内部的空行逐行保留。`Mixed` 和 `Styled` 要求输出为单行非空、起止容器上下文相同的普通段落。`Mixed` 采用受保护的行内拼接规则，并非所有内联输出都经过这种编码。
- `OwnerView` 的可观察字段不包含所有 CSS、图片尺寸、任意自定义对象或像素。未知页面不应由这个规范子集的解码器替代实际 Markdown 解析。编辑意图到 `D′` 的检查采用上面的操作声明。

[OwnerRows.same_selection](OwnerRows.v) 在同一条已接纳轨迹上使用历史记录的行和属性。整组代码由第一个块的位置和逐行续接标志确定。`two_walks` 把逐行比较与首块比较接合，要求 `aligned` 中的 Qt 键、相邻关系和文字对应同一组观察。可见区裁剪、当前 `FenceIndex` 的有效性、实际字体测量与制表位取整仍有外部条件。图中依赖关系只能说明证明项使用了哪些声明，不能替代这些条件的核对。

## 内核检查

在仓库根目录执行 `python3 -B formal/check.py --audit /tmp/guidance-proof-audit`。核验使用 Clang 读生产定义，按实际依赖顺序编译并对整组模块执行独立的 `rocq check -silent -o`。受信任的上下文和本次运行的精确输入分别保存在 `kernel-context.txt` 与 `manifest.json` 中。生成的 Rocq 模块在 `generated/`，可对照具体提取器审查。

[核验脚本](check.py) 要求公理、依赖类型自包含的常量、不安全递归和跳过正性检查均为空。要求 Set 保持谓词性，禁用用户重写规则。Corelib 的 `eq` 和 `eq_true` 单独记在索引条件中。出现其他上下文、未知摘要格式或核验时输入变更均不能取得核验结果。报告插件在独立进程中只读分析已核验的内核项，未参与这些证明的构造。

## 如何追查一个前提

1. 用 `proofs.html` 打开定理，区分其参数、顶层命题、嵌套量词和结论。再查看 `interfaces.csv` 的函数类型、谓词正文与构造器类型。归纳类型的构造器可以要求证据，即使最外层只出现一个状态关系。
2. 在 `binders.csv` 按声明和路径找参数。外层 let 已代入，命题参数和函数参数分列。隐式设置取自 Rocq 的参数元数据，不表示该参数无需证明。模式分支和定义中的前件不能直接当作调用者无条件承担的义务。
3. 在 `applications.csv` 按调用者、目标和参数位次查看实际传递的项。局部变量可能来自上层，也可能是刚刚拆解的证据。部分应用可能将剩余参数交给高阶调用。需要回到该项的上下文判断来源。JSON 另存正文引用、类型引用和按声明可见的接口。
4. 最后检查 Clang 提取器是否同时覆盖了输入来源、分支、返回值和调用顺序。静态源代码清单、出现次数和依赖链大小都不表示 C++ 覆盖率。

例如 [SemanticInput.update_exact](SemanticInput.v) 位于 section 内。section 结束后该条件是 `after_inputs` 的第五个参数。[position_and_pair](SemanticInput.v) 在该位实际传入 [WeightedRows.after_splice](WeightedRows.v)，前两个函数参数传入 `holds`、`updated`。更外层的初始索引一致性、长度界和命令条件仍须另行检查。仅凭文件中出现 Hypothesis 无法判为全局公理。

## 同一条序列上的条件

| 层次 | 本层推导 | 仍依赖的条件 |
| --- | --- | --- |
| 初始版本 | [cold](HistoryPublication.v) 构造同一原文的树、空历史、合法选区和初始归属。 | 初始票据在上限内，原文能装入存储。初始 Qt 段落是观察。总入口从第零步检查与重读结果的一致性。 |
| 操作前缀 | [projects](ObservedSession.v) 从每个已接纳步骤计算后继。[bind_command](ObservedSession.v) 从同一前缀计算上一观察，编辑和恢复步骤使用各自的格式字典。 | 调用顺序、段落属性、表格布局和信号是观测。只在推导通知重建的文字时要求 `QtCalls.truthful`。 |
| 带格式的观察 | [native_iff](FragmentCoverage.v) 与 [native_gate_iff](SemanticProjection.v) 同时要求片段连续覆盖、块属性和完整原始单元匹配。相同的缺失位置不能使候选通过。 | 比较对象是已采集的值。不同读取同时报告错误内容，或未观察的属性不同，仍可能无法识别。终端段落标记、原始字符和正文索引的规范化各有坐标。 |
| 复制与粘贴 | [ClipboardTrace](ClipboardTrace.v) 将有序的外部代码归属、替换后实际位置、原文和同一历史轨迹接起来。[ClipboardOrigin](ClipboardOrigin.v) 保留复制时逐位置的类型与对象字段。 | 入站代码从已识别的显式区域开始。检查后实际写入须对应同一次操作。任意网页的 DOM、嵌入资源和接收端 MIME 解释仍在边界之外。 |
| 显示变化 | [LiveEdit](LiveEdit.v) 的编辑器类型要求缓存帧属于当前版本。[EditClosure](EditClosure.v) 推出显示命令保留编辑器内容。[AuthorityTrace](AuthorityTrace.v) 检查每一步的属性和结构。 | 任意 Qt 观察可能不符。定位分歧的定理不能直接推出所有运行都没有分歧。 |
| 块计划 | [write_version](OwnerVersions.v) 使用 [完整消费的改动序列](BatchAssembly.v) 或对实际拥有者重新导出的载荷。每个值先重读，按区间落在原文中。 | `planned` 须命中，检查点的修订仍有效。位置依据所读的行索引、对象和格网。新载荷要满足存储的标量约束。 |
| 区间恢复 | [complete_issuance](RecoverySites.v) 从持久片段和隐藏标记推出恢复请求。[derived_delivery](RecoveryInputs.v) 将它们接到有序授权、载荷选择和新根。 | 保留段来自同一次输入树更新，隐藏标记来自同一原文版本。各次追加与提交时的修订要有效。未解析的普通文字、跨表和样式编码回调仍可给出错误拼写。 |
| 编码与重读 | [saved_objects](ObjectDelivery.v) 给出裸公式、图片片段耗尽其他提议时的逐次提取与词法顺序。[CellEdges](CellEdges.v) 覆盖字段边缘及任务前缀。 | 对象串的邻接定理限定为同类词法流。CSS、链接和注音会改变外层路径。位置正确不保证一次跨区改动能在整篇文档中保留全部语义。 |
| 归属与空间 | [bounded_root](PublishedRuns.v) 允许空载荷和相邻输入。由写回计划重算存活位置，按完整新原文重建引用和词法流。 | 机器有符号宽度、原文容量及写回过程中最大版本的容量仍有界。逻辑页序不涵盖 C++ 对象生命周期或实际文件映射。 |
| 撤销重做 | [restore](RestoreVersion.v) 把恢复的内容与对应片段一起安装，保留当前换行依据并推进票据。合并、分散回放、拒绝和历史裁剪维持快照对应。 | 分散命令须满足 [跨度条件](TraceHistory.v)，合并由旧命令和分组判断控制。恢复成功依赖有效目标和两个提交时刻。 |
| 旧版尾注 | [FooterTransfer](FooterTransfer.v) 约束字段继承，[OwnerRewrite](OwnerRewrite.v) 约束重组后的两份原文。 | [CommitOrigin](CommitOrigin.v) 由实际回执推出旧字段转移和单次提交。直接粘贴的版本转移仍只接纳无需回调修订的 Installed 结果。识别旧标记和 JSON 载荷的端到端语义仍需接合。 |

## 可信边界

- **MD4C** 作为外部解析契约。项目仍需负责输入字节、回调归属、坐标转换、遮蔽次序和接缝处的重新分词。新词法流中的位置正确不蕴含旧标记在新上下文中有相同语义。
- **Qt** 不作可靠性公理。把块、片段、通知、恢复读窗、样式字典和临时文档的结果当作观察。要求正确报告的性质都应带有相应的条件，或由宿主核对后才产生证据。
- **提取与执行** 依赖源码与构建参数固定、Clang 的解析、受支持表达式的翻译及人工建模的循环。Rocq 检查建模结果。没有 C++ 语言执行语义到整套翻译器的元证明。
- **持久化** 本文档中的发布指内存原文版本的提交。文件写入、冲突、断电恢复、字体栅格化及外部程序如何解释剪贴板内容不从这些结论推出。

历史编号和各分支入口见 [原缺口清单](OPEN_OBLIGATIONS.md) 与 [当前分项推导](PROGRESS.md)。
