# 写入证明的范围与依据

> 这是历史推导记录。当前主命题、接入条件与审查范围见 [README](README.md)。

编号沿用 [1:2027-26 清单](OPEN_OBLIGATIONS.md)。生成模块在 [check.py](check.py) 登记。下述定理量化输入及观察结果，Rocq 内核检查推导。提取器读取 Clang AST 时会核对分支、数据与调用参数，手写的循环翻译及 Clang 仍属于可信边界。证明没有给 Qt 通知或屏幕像素预设正确性。对观察不完整的路径，只能使用定理明确给出的条件结论。

## 总入口和可信边界

[IntentTrace.from_open](IntentTrace.v) 为每次已接纳的动作核对它的语义授权。[OwnerView.from_open](OwnerView.v) 用具体读回器核对规范域内的版本。[TransferClosure.from_open](TransferClosure.v) 组合以下操作序列、实际回调、候选核对和历史转移。成立条件、调用证据与未覆盖的生产路径见[写入证明的假设与核验](ASSUMPTIONS.md)。

### 修改后的文档

[StyledPayload.mixed_row](StyledPayload.v) 证明受保护的文字、公式、图片和代码在行内重新分词后的载荷。[OwnerSequence.round_trip](OwnerSequence.v) 从一串原文读回有序的段落和代码块，解码器没有预先获知宽度、数量及类型。[InlineOwners.any_sequence](InlineOwners.v) 对独立行内代码和代码块免除额外词法前提。带样式内容和受保护的混合行须为普通单行段落。[OwnerPublication.published](OwnerPublication.v) 读取发布后的实际切片，再将它与两侧保留区间组合。详见[适用条件](ASSUMPTIONS.md)。

[OwnerRead.materialized](OwnerRead.v) 排除用空投影掩盖解码未完成的情况。[OwnerSpacing](OwnerSpacing.v) 将额外空行与必需分隔分开。[OwnerText](OwnerText.v) 在读回行内标记之前先完成段落、横线、标题和引用定义的分派。[TableDocument](TableDocument.v) 从表格分隔行恢复列数和对齐，再通过 [TablePayload](TablePayload.v) 和 [OwnerCells](OwnerCells.v) 按行列恢复现场内容。此处限于规则矩形表格，单元格包含一个受支持的内容项，代码块内部可以任意多行。

[OwnerComparison](../src/document/ownercomparison.h) 是编辑回放和选择剪贴板格式共用的逐位置比较。[OwnerOffer.through_version](OwnerOffer.v) 在同一次提交中连接独立 HTML 片段和实际插入区间。[WebMaterial](WebMaterial.v) 核对列表前缀之外的内容保留，包括开头空行。来源的 HTML 语法、原生观察和接收软件的解释仍有边界。

### 布局与复制

[OwnerSurface.listing_rows](OwnerSurface.v) 将重读得到的代码拆成首行和续行。[OwnerRows.same_selection](OwnerRows.v) 从相同的现场观察取回一组代码的末尾，同时约束原文、复制的三个通道与行框。质量检查以非空有效行框及实际可见区域为条件。对连续两个相同语言的块，分组还依赖块身份和单元格归属。

- [VisualRows](VisualRows.v) 窗口排版使用实际绘制的分片。共同的行框负责正文、选区、装饰、公式定位与光标附近的重绘。`visible_owner` 对有正尺寸、正行距且已进入视口的有效代码行推导行号及底色。没有假定 Qt 的编辑镜像等同于显示布局。
- [TabGrid](TabGrid.v) 等宽制表位按四个实测空格的宽度计算，对齐下一格。DPI 换算按精确比例证明，设备舍入是外部条件。
- [ClipboardWhitespace](ClipboardWhitespace.v) 在空白可观察的 UTF-16 序列上证明代码选区的三个公开通道。HTML 代码由 [ClipboardHtml](../src/document/ruby.cpp) 按代码组一次输出。`exact_packet` 约束语义内容及归一化后的换行，`no_padding` 排除凭空插入字符。[ClipboardIngress.terminal_owner](ClipboardIngress.v) 约束快速插入路径不能吞掉末尾普通空段。

## 操作入口

[SemanticProjection.at_every_action](SemanticProjection.v) 以操作前缀推导正文基线，允许操作没有文字通知。[普通通知定理](BodyProjection.v) 只在通知范围可信时用于计算正文。格式和结构的核验独立于此条件。对任意重新解析的候选，[逐片段比较](AuthoredFormat.v) 和 [结构比较](SemanticChange.v) 将复用约束扩展到标题、任务、编号、缩进、段落样式、代码、公式、图片、链接、注音和表格。比较使用当前模式参与保存的属性，Qt 返回值与解析上下文仍需可靠采集。

[SourceSurvival.next_version](SourceSurvival.v) 把本次实际选择的载荷接到下一版本的原文树及新词法流。它对已通过容量、边界和版本条件的局部提交成立。失效命令、原生控件观察和任意编码器产生的内容仍各有条件。

## 写回路径的接合

### 逐块写回

[OwnerVersions.write_version](OwnerVersions.v) 对一次有计划的块写回同时给出新版本、逐块观察、实际写入位置、幸存原文和新词法流。证明的输入条件集中在 `validVersion` 和 `authority`。其中 `Export` 表示重新生成改过的块，`Reconcile` 表示先按块合并输入回执再决定保留或重写。

| 生产函数 | 从前一步得到的证据 | 还需区分的范围 |
| --- | --- | --- |
| `EditedBlocks::plan` | [covers_all](ReceiptSelection.v) 把非空输入间隙对应到现场块，`plan_provenance` 排除无输入的多余块。 | 有计划才使用这条路径。正文列、行索引和旧版坐标取自输入观察。 |
| `reconcileWritten` | [recombine](BatchAssembly.v) 将分组结果合回同一条原始改动序列。每个块消费非空的一段，末尾没有剩余项。相同文字按原文起点和计划次序区分。[recorded_exact](BatchAssembly.v) 把原事务的实际写出值和长度接到该结果。 | 旧事务直接复用时，原事务的保留段可能比整块重写更细。等价的是输出字符串，不能把两套区间当作相同的物理树。 |
| `replaysOwner`、`exportEditedBlock` | [native_replay](OwnerAcceptance.v) 根据实际比较的片段推出块签名、各位置的属性和表格边界。[fresh_sound 与 corrected_sound](OwnerAcceptance.v) 覆盖原拼写、压缩后拼写、现场导出和插入帧。 | 单个读窗内的观察不自动代表合并后的全篇语境。新导出也必须通过重读。局部方案未获证据时继续走其他保存路径。 |
| `freezePlan`、`publishFrozen` | [coordinates](BoundPublication.v) 从有序范围、原始切口和新载荷推导拼接合法性。[change_prefix](IntermediateSeams.v) 证明改动前缀不影响后续隔开的切口。[packing](AdjacentOwners.v) 把相接的改动按真实保留段归入同一个间隙。 | 容量检查覆盖中间峰值。底层存储要求新输入的代理对合法。没有给任意输入字符串预设此性质。 |
| `Edit::stage`、`Edit::commit` | [checked_publication](BoundPublication.v) 由上述条件推导写入成功、版本内容、每个块的新切片及未授权位置逐单元保持。每次转移都使用同一份新根。 | 普通路径仍要求活跃版本一致、原文树自洽且没有需要联动重写的旧版位置记录。 |
| 后续操作 | [packed_origins](PublishedRuns.v) 证明合并相邻写入不改变归属关系。[next_root](PublishedRuns.v) 对新的完整拼写重新派生词法流，并给出下一步可用的原文存活关系。 | 这里计算的是逻辑归属。物理页缓存、异步更新以及操作后实际 Qt 再次提供的块、位置和格式仍是独立观察。 |

### 全文候选与局部恢复

[SemanticProjection.checked_offer](SemanticProjection.v) 和 [stale_result](SemanticProjection.v) 对 `flushContent` 选取的原文候选同时给出字符串和精确标志。[提取器](reconciliation.py) 读取表格字面拼接、结构候选、列表同级项、旧原文及 `Baseline::apply` 的空导出、标准导出、左右切口、合并与仅插入路径。只有拟提交的同一串通过重读才可用作精确提议。新旧导出串相同不能绕过核对。

[StructuralRoute.body_replay](StructuralRoute.v) 的重读输入是整篇投影。投影包括原始单元、块序列、行内属性、表格对齐和按模式保留的布局。若现场与上次观察不同，候选重读却仍是上次观察，则该候选不可经精确路径提交。程序继续尝试其他已有的保存路径。此结论未给 `publishGaps` 最终拼装的每个结果赋予精确标志。

### 区间恢复

[NoteOrder](NoteOrder.v) 对任务标记与表格样式的原文区间证明页摘要在分组后不变。已登记区间在同一版本内按序，删除其中任意子序列不改变剩余顺序。这里使用既有子树裁剪得到原有顺序的子序列这一条件。冷页读取与物理对象共享另需核对。

[RecoveryBounds](RecoveryBounds.v) 从右侧固定标记和左侧已处理位置推出所有候选范围的取值界。即使可见坐标映射不可靠，正反两次扫描也不能越过已预留的隐藏区间。该性质不能单独识别重复文字中正确的编辑目标。

[GapProgress](GapProgress.v) 计算变化中的私有文本树坐标，证明逐次裁掉公共边缘与保留完整授权区间给出同一份原文。[RecoveryBatch.publish](RecoveryBatch.v) 将隐藏标记、现场编码、区间次序、版本检查及最终提交接合。实际回执可以为零宽，载荷可以为空。对没有旧版尾注的版本，结论包含每次发出的切片、授权外逐位置保持与重新分词。确定载荷的具体编码器需要另行推导。

### 编辑与历史

[SessionHistory.every_action](SessionHistory.v) 对从打开的文档开始、由 `Step` 构成的任意长度序列，给出每个前后状态的版本、原文归属、紧凑撤销栈与完整快照栈的关系。写入范围来自现场块计划，重做分支、合并和历史裁剪分别处理。[RestoreVersion](RestoreVersion.v) 把回放端点接到 `Edit::restore`。复原使用保存的原文和片段序列，保留当前文档的换行依据，修订号随发布前进。拒绝回放不会弹出记录。

[CapturedRows](CapturedRows.v) 从同一份历史内容派生当前块的字符和对象数据。逐行比较保留相同位置的公式源码和显示模式、图片路径、说明、标题。模式相关的外观和图像布局仍从属性观察中取得。输入日程必须匹配旧块并通过跨度检查。可以从已获证据的块计划或按输入间隙的恢复写回建立新版本。任意历史事件与原生 UI 调用之间的完备性还没有证明。

[RecoverySites](RecoverySites.v) 从两条坐标轴上的有序片段推出请求集合与非空输入间隙的双向对应。[RecoveryInputs](RecoveryInputs.v) 将实际请求中的新旧端点用于裁剪和重读。[RecoveryWindow](RecoveryWindow.v) 检查可见范围、表格身份和首个通过的候选。恢复回调的表格与普通文字仍有部分分支依赖外部值。

[ObjectRange](ObjectRange.v) 与 [ObjectDelivery](ObjectDelivery.v) 在单段、无外层样式且选中的片段都是图片或公式的范围内，从 UTF-16 裁剪长度计算重复次数，证明实体、两侧可选分隔注释与对象重读的顺序。图片键使用已编码的标题与尺寸字段。真实旋转记录、全局语法环境及外部读取器仍有单独条件。

## 7　竞争与重新配对

- [ParserBytes](ParserBytes.v) 和 [ParserPositions](ParserPositions.v) 从 [编码器](../src/document/parserbytes.h) 的逐标量输出推导 UTF-8 批次长度和 UTF-16 边界。孤立代理项仅在解析副本中替换。MD4C 为给定字节串产生的回调流是外部输入。
- [CallbackRows](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/CallbackRows.v)、[EscapeEvents](EscapeEvents.v)、[EscapeOwnership](EscapeOwnership.v) 与 [TargetRows](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/TargetRows.v) 从回调推导行、跨度和作用域。转义及括号不能从其他行借用。链接已结束时，后续 LF 不属于该目标。
- [HtmlOwnership](HtmlOwnership.v)、[FastPaths](FastPaths.v)、[ReferenceSelection](ReferenceSelection.v) 和 [ReferenceRanges](ReferenceRanges.v) 处理引号、注释、样式边界、跳过扫描的条件、不可见定义前缀及原文区间。
- [CallbackLines](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/CallbackLines.v) 连接原文行号和裁剪后的真实事件。[CellShield](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/CellShield.v) 对代码字段分别核对原文与遮蔽串，二者的 UTF-8 字节数允许不同。[SearchState](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/SearchState.v) 证明四个搜索缓存与无缓存扫描在各字段上等价。[FormulaFields](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/FormulaFields.v) 从字段内的命中推出回调、原文载荷和可逆切口。[BoundaryRanges](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/BoundaryRanges.v) 将辅助转义和分隔插入限制在所属字段。
- [FormulaEdges](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/FormulaEdges.v) 的 `authored_pair` 约束首个可用结束符，`delete_formula` 保留混排对象的序号。[FormulaReceipts](FormulaReceipts.v) 核对载荷宽度。遮蔽串只用于搜索，取值使用原文。
- [DelimiterCompetition](DelimiterCompetition.v) 的 `fresh_seam` 只接收外部解析器及原文。[SeamReparse](SeamReparse.v) 和 [SeamSequence](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/SeamSequence.v) 从新拼接的串重新生成位置及分派。重分词可以改变边界。这里未证明任意第三方语法与 Guidance 语法一致，也未从所有修复分支推导相同的原文投影。

[GridAlternatives.dispatch](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/GridAlternatives.v) 对已判定的表格行载荷连接原始分列、完整字段合并和行内分列三条路径。给定分列结果与代码结束位置，[ColumnSequence](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/ColumnSequence.v) 和 [FieldAssembly](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/FieldAssembly.v) 推出单元格、段内分隔和空白间隙。原文与范围确定唯一载荷。[ReceiptOrder](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/ReceiptOrder.v) 和 [FieldSequence](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/FieldSequence.v) 证明一次整行扫描得到的公式区间互不重叠，替换或删除后以新串重分词。合并候选与代码端点可以任意变化，证明覆盖所有选择的原文范围。候选本身是否对应作者意图仍取决于词法判定。[PaddingResume](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/PaddingResume.v) 证明独占行公式只跨过 ASCII 空格和制表符，后续搜索区间及绝对位置保持。

[RepairCoverage](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/RepairCoverage.v) 的 `sweep_to_reparse` 从分段的原文、单元格间隙、扫描结果和标签换行选择生成区间，推导区间有序且不交叉，保存的内容等于扫描器选中的原始行。它调用 [RepairSeams](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/RepairSeams.v) 完成折行和重新解析。`folded` 也保护紧邻错误行的 LF。[MarkupToken](../src/document/markuptoken.h) 用原文及实体解码后的字符计数生成占位符。[TokenCount](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/TokenCount.v) 将逐槽计数和最小值选择接到标记生成。[TokenIsolation](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/TokenIsolation.v) 与 [TokenProjection](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/TokenProjection.v) 证明查找不会提前命中，包括原文被分段、隐藏或与解码结果交错的情形。适用条件是每个输入出现次数受相应通道约束。第三方 HTML 导入器若额外复制、生成或丢失占位字符，不能只靠这个结论推断最终 Qt 文档。

## 1、2　横线

[RuleOwnership](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/RuleOwnership.v)、[RuleWrite](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/RuleWrite.v) 和 [RuleSeam](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/RuleSeam.v) 对应 [正文绑定](../src/editor/bodyowners.h) 和 [writeRules](../src/editor/editor.h)。连续横线按有序区间处理，中间不可见内容与末尾实际空段分开核算。原文计划要求切口合法且两翼可辨。混合选区不能仅凭一个段落分隔符取得整行授权。

[RulePublication](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/RulePublication.v) 的 `one_publication` 将同组的物理行与正文间隔按序号绑定，并从单行授权推到修改、重分词和逆操作。[RuleHistory](RuleHistory.v) 的 `delete_history` 从片段端点推导局部撤销及重做，`stable_frame` 计算稳定帧内的分派次数。[RuleBatch.write_group](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/RuleBatch.v) 将连续多条横线的正文序号、原文整段授权、撤销及末尾空段计数一起核对，要求对应的正文块确实具有横线属性。处理多条横线时，段内间隙只能包含换行。

[BandOwnership](BandOwnership.v) 把分片交界映射到同一个设备坐标。两个分片都启用接缝裁剪时，交界处不会重复取得像素。对按序排列的半开区间，裁剪内的像素只属于一个分片，舍入后高度可以为零。重复脏区重画还需要系统按当前背景和内容替换受影响的像素。实际 Qt 坐标映射、字体栅格化及窗口合成属于外部边界。

## 4　输入与粘贴

[CompositionLifetime](CompositionLifetime.v) 和 [InputStream](InputStream.v) 约束预编辑前后的逻辑选区、替换和失效。[DropOwnership](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/DropOwnership.v) 分别推导两个方向的本地移动及外部投递回执。[DropPayload](../src/editor/droppayload.h) 在插入前后按选区读取原始单位、行内片段、段落边界和相应的列表、单元格格式。[DropFormats](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/DropFormats.v) 的 `checked_move` 从连续覆盖和两次比较推出每个位置的格式一致，允许片段分拆与合并。

`native_move` 和 `different_payload_kept` 对有效线性原选区、已确认位置和长度的非空插入推导移动或撤回副本。原选区端点必须对应插入方向。回撤结论针对原始单位，依赖插入确实只影响申报区域。实际 Qt 格式相等性和矩形选区的原生移动语义另需约束。[WebFields](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/WebFields.v) 约束 HTML 属性及样式写入位置，Qt 生成富文本片段的行为仍是外部观察。

## 5　定位、原文树与授权

- [ColumnBinding](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/ColumnBinding.v) 的 `anchored` 从候选差异的逐段核验推导两串坐标及稳定锚点的出现次数。未决重复字符不获授权。对象另按序号与载荷核对，缺失的 LF 必须有实际的原文行尾。
- [PageSearch](PageSearch.v) 的 `binary_search` 复用 [BoundarySearch](BoundarySearch.v)。`descent` 与 `tree_gap` 证明有序稀疏页的双向剪枝和展平查找等价，`bound_in_tree` 连接到 [QtOwnership](QtOwnership.v) 的整段授权。
- [PageSplice](PageSplice.v) 的 `retained_iff` 给出任意原文单位跨编辑仍存活的充要条件。`merge_exact` 要求两个坐标轴都连续，`ordered_history` 证明投影多次更新后仍有序。[PageRegroup](PageRegroup.v) 的 `all_layouts` 与 `sparse_layout` 证明任意层次的连续子页重新分组保持两侧查询和范围授权，允许不含原文的页。未逐条推导物理页的最小占用率、冷页读取、内存所有权与 C++ 有符号偏移不溢出。

[PageProvenance](PageProvenance.v) 证明任意插入、删除和页重组以后，两条坐标轴上的存活点保持一一对应及相同的先后次序。每个获得写入授权的空隙都排除这些存活点。[SourceSurvival](SourceSurvival.v) 还从实际提交得出保留位置的 UTF-16 单元与旧版本相同。

[LegacyFooter](../src/document/legacyfooter.h) 统一读取和写回时的旧尾注边界。[LegacyOwnership](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/LegacyOwnership.v) 将注释与其前后分隔拆开，要求新旧读者命中且完整标记存活。[FooterTransfer](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/FooterTransfer.v) 按原始对象位置继承记录，新增对象使用空值。它证明字段输出顺序和解码结果，并接入两次公式扫描。数组合法性取决于 JSON 解码器。合并候选是否符合作者本意和底层写入器是否成功，仍有独立的前提。

## 8　段落、标题和列表

[ParagraphCommand](../src/editor/paragraphcommand.h) 在标题、列表、任务、引用等命令前保存原文归属，命令后核对文档、版本和两端位置。[StructuralIntent](StructuralIntent.v) 对连续段落和零宽空段分别授权。[NumberedParagraph](NumberedParagraph.v) 从有效列表排名推出可表示的非负十进制编号，即使一个字都没输入也有相应原文数字。改号时不能复用旧号。字母等其他编号样式仍依赖 Qt 输出。复杂选区和跨表操作另有入口。

[ParagraphWire](ParagraphWire.v) 连接列表序号、引用层次、续行缩进、软硬分隔和末尾空段数。[ParagraphEdges](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/ParagraphEdges.v) 核对字面行首、首尾空白和快速分支。列表序号必须按实际块复核。段落外部的引用、缩进和列表列宽按所属容器解释，用户正文保留独立的编码路径。

[DecimalWrite.issued](DecimalWrite.v) 对普通十进制点号编号连接列表排名、数字反解、容器读取、命令写入、逆操作和下一版本。数字最多九位，可以没有正文。十位数字的十进制打印不能保证被 Markdown 读成列表。

## 9　强调、链接、注音和 CSS

- [ReadableLabel](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/ReadableLabel.v) 对任意引用环境恢复普通标签，透明字符可以直接显示。[HtmlSequence](HtmlSequence.v)、[StyleFrames](StyleFrames.v)、[MarkFrames](MarkFrames.v) 与 [EmphasisGroups](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/EmphasisGroups.v) 将字段、分组与嵌套样式接到整串词元。重新生成样式时跳过不闭合的 CSS 声明，未编辑块的原文不经过该生成器。
- [ReadingFrames](ReadingFrames.v)、[ReadingWire](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/ReadingWire.v) 和 [ReadingPayload](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/ReadingPayload.v) 约束注音分组、标签事件、基文与读音。恢复前检查两个端点和所属段落。基文语法和标签回调仍有各自的适用条件。

[StyledPayload.exact_styles](StyledPayload.v) 对嵌套样式、文字、链接和内部对象逐个核对载荷及外层样式顺序。该结论针对生成的结构和当前解析语法。可视字体和被丢弃的非法 CSS 不在保真范围内。

## 10　代码

[CodeOwners](CodeOwners.v) 和 [StyledCodeField](StyledCodeField.v) 分开处理代码段归属、表格字段和样式。[CodeIndex](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/CodeIndex.v) 的 `same_index` 与 `exposed_deletion` 使用删除前的整串坐标，检查接缝处暴露的反引号。词法判断需要完整的旧原文和已确定的外围容器。

[StyledCodeRun.delivered](StyledCodeRun.v) 从加粗、斜体和删除线的实际标志推出独立行内代码的解码载荷、包裹样式和重分词结果。与相邻对象间的边界另见 [CodeSeam](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/CodeSeam.v)。

## 11　公式与图片

[DraftCommit](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/DraftCommit.v) 对应提交前后的对象和草稿核对。保留用户写入的 TeX，排版展开不会替代原文。[ObjectOccurrences](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/ObjectOccurrences.v) 按对象实际出现位置编号，允许 Qt 拆分或合并相同格式的片段。[ImageRecord](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/ImageRecord.v) 处理尺寸、旋转字段、原图及标题的可逆转义。[ImagePixels](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/ImagePixels.v) 以正比例观察为输入证明像素取整及上界。[ImageRefresh](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/ImageRefresh.v) 对应 `Formatting::picture`。原图缺失而显示文件可读时，文件名、监听路径和角度一同切换，过时的通知不会重定向最终读取。十进制浮点库、旧 URL 记录的兼容解码、外部图片文件和哈希无碰撞均不由这些定理保证。

[MixedPublication.write_mixed](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/MixedPublication.v) 对公式、图片、行内代码组成的序列，从两翼拼写推导合法 UTF-16 切口。接受的更新将新树、重分词、对象载荷和逆操作联系起来，包含替换为空的情况。该入口要求旧、新串都满足容量上限。

## 12　表格

[CellEdges](CellEdges.v) 将单元格边缘空白编码为可逐个反解的实体，证明内部内容保持，列填充剥离不改变已保护的字段。字面复选框在非列表字段中不构成任务，实际任务项在有无标签时都保留标记。整表和整格恢复共用 [CellField](../src/document/markdowntable.h) 的前缀与字段收尾，部分选区不添加结构前缀。

[CellSelection](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/CellSelection.v) 从行列范围和 `cellAt` 观察推导锚点访问次数。合并区域的别名不会重复处理，同文单元格按坐标区分。复制保留合法跨度，正文删除绕过单元格框架。[CellClearing](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/CellClearing.v) 的 `accepted_iff` 对任意两份通知区间给出验收的充要条件。`planned` 证明倒序物理删除与正序回执的一致性。[StepReceipts](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/StepReceipts.v) 的 `group_cells` 从一组非空切口恢复每个中间长度和幸存原文。[CellIdentity](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/CellIdentity.v) 将这些回执接到任意一套位置标识，证明物理删除和撤销记录保留完全相同的出现序列。

结构删行列由 [GridCommand](GridCommand.v) 和 `checked_action` 校验范围。[GridHistory](GridHistory.v) 恢复列和行格式以及两端光标。[RootRoute](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/RootRoute.v) 和 [WholeReplay](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/WholeReplay.v) 覆盖跨框架历史。[BreakOwnership](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/BreakOwnership.v) 处理尾段。合并跨度来自导入及复制时的逻辑格网，任意第三方缺损网格、嵌套表格与 Qt 自身合并拆分算法不在该结论中。

[TypedCells.full_cell_payload](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/TypedCells.v) 在原生可编辑位置投影上推导矩形删除回执。保留格式、对象载荷和单元格边界的完整类型。首个段落头不占用可编辑位置。对象相同或可见字符相同不会合并出现位置。

## 13　选择、历史和外部刷新

- [HistorySelection](HistorySelection.v) 把有向端点、版本和原文归属接到局部片段、整篇和分散片段的实际回放。无选区记录的通知只提供回退点。合法端点逐个复原，失效端点各自限界。[TraceHistory](TraceHistory.v) 处理命令合并、分支清空、失败不弹栈及容量变化。[DirectedHistory](DirectedHistory.v) 的 `from_open` 将带版本、格式与选区的紧凑命令和独立的完整文档栈逐步对应，涵盖局部合并、分散回放、权限拒绝与跨视图返回。[StepReceipts](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/StepReceipts.v) 还核对输入法两次分离替换的执行顺序与最终删除位置。多段回放需先通过有序范围和容器权限检查。
- [SelectionTrack](SelectionTrack.v) 处理拖选、延迟弹层和被动显露。[SwitchMapping](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/SwitchMapping.v) 处理源码与正文的定位，逆向复用要求文档身份、修订及对应端点仍有效。未绑定的内容只能给出限界后的导航提示。
- [ReloadView](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/ReloadView.v) 对应 [刷新映射](../src/editor/reloadmapping.h) 和 [Editor](../src/editor/editor.h) 的 `sameReload`、`reloadRows`、`installReload`。重复刷新先跳过同一文档、相同内容与显示方式的干净快照。`reuse_and_place` 把原文树接受的同一组变更接到保留片段内的位置。正文与源码各自使用所在视图的 UTF-16 坐标。插入时，选区起点跟随后文，终点留在左边，文末追加保留旧末点。对被替换的字符只证明位置限界、避免切开代理对及方向保持。[ReloadTrace](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/ReloadTrace.v) 的 `any_reload` 从单个替换段扩展到任意多个区间，选区两端可以位于不同的段。若有多种相等的对齐，结论相对已经验证的那份对齐成立。原本滚出屏幕的光标不触发追踪。布局完成后的实际像素和窗口管理器行为另计。

[HistoryWalk.any_boundary](HistoryWalk.v) 从任意已接纳的历史序列出发，沿一个方向连续回放再反方向返回，恢复完整图像、版本、归属和有向选区。前提是反向栈仍能保留这段命令，且回放满足允许变更的条件。权限拒绝分支由 [DirectedHistory](DirectedHistory.v) 另外处理。

## 高亮、装饰线与输入法

- [HighlightHeight](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/HighlightHeight.v) 与 [HighlightLayout](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/HighlightLayout.v) 对连续的不透明纯色高亮计算普通文字行的最大高度。原生背景不被替换，含对象的行不向其他行提供高度。额外像素总数等于所缺高度和可用空间中的较小值。临时组合区间不获得高亮附加条。
- [LeadingAllocation.optimal](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/LeadingAllocation.v) 给出两遍行距分配的可行性等价式。若存在满足所有行目标高度的分界，则实际算法找到的分界也满足。若原生行框有序且不相交，即使空间不足，`no_overlap` 也保证分界不会穿过相邻行框。实际字形所占横向像素与设备变换仍是外部观察。
- [StrokeCoverage](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/StrokeCoverage.v) 约束按行、线条种类和横坐标排序后的分段。颜色覆盖范围保持，度量可跨越预输入间隙，墨迹不能填入该间隙。排序结果、字体度量和实际光栅化是外部观察。
- [PreeditObject](PreeditObject.v) 从 Qt 传来的对象位置和行内列反推块首，排除临时文字。对于有对应块的原始对象，任意长度的预输入都映回原有位置。该性质不保证 Qt 总会正确返回块、宽度和基线。

- [GridEvidence.certified_grid](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/GridEvidence.v) 对源码和公式输入框检查实际格式覆盖，忽略输入法借用的临时位置。`only_gap` 和 `never_leaks` 证明裁掉跨预输入区间的格式不会剥掉区间外原本覆盖的文字。字体文件是否存在、字符能否栅格化仍取决于系统。

## 剪贴板的两个方向

[ClipboardPolicy](ClipboardPolicy.v) 按有序的选区边界判断粘贴目标。直接比较 HTML 与 Markdown 中的行、单元格归属、文字、图片和公式出现序列。代码区域还要按已识别的标记恢复并核对实际载荷。

[输入到重读的完整路径与条件](TRANSFER.md) 按实际的源码、正文和历史状态说明核验范围。原始标记丢失时，正文和源码可能一起退化成相同的普通文字。为排除这种情况，[ClipboardReceipt](ClipboardReceipt.v) 在恢复全部标记后重新读取片段，要求单元格、文字、语言和代码属性都符合输入。没有通过核对的临时文档不用于富文本写入。

[DirectPaste](DirectPaste.v) 从原文切片的发布结果计算新根和幸存位置。[ClipboardTrace](ClipboardTrace.v) 将这次写入置于同一条历史轨迹。[TransferClosure](TransferClosure.v) 接合上述证据与后续复制的可观察内容。完整条件和最早分歧见 [AuthorityTrace](AuthorityTrace.v)。

[WebCarriers](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/WebCarriers.v)、[PasteScan](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/PasteScan.v)、[ClipboardMath](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/ClipboardMath.v)、[PasteDelivery](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/PasteDelivery.v) 将浏览器提供的显式公式源、显示副本、图片、链接、代码和表格分开。先在独立片段中取回公式，再进入普通文字转义。保留多对象，不从位图猜测 TeX。外部 HTML、Qt 的导入结果以及嵌入对象名称的实际对应仍是观察条件。

[PublicText](../src/editor/publictext.h) 直接从逻辑片段生成对外 Markdown。私有拼写单独保存在 `application/x-guidance-markdown` 和原有富文本通道。公开纯文本、Markdown、随图片附带的正文文件以及导出 HTML 前的对象替换分别由 [PublicClipboard](PublicClipboard.v) 和 [PublicBlocks](PublicBlocks.v) 约束。

- [PublicTransfer](PublicTransfer.v) 的 `every_channel` 组合源码分支、仅复制可见标签、纯图片和混合选区。在同一份公开观察下，替换任意私有版本不会改变四种公开输出。这里的 HTML 指交给 HTML 序列化器的语义内容。
- `text_roundtrip`、`raw_code`、`raw_tex` 核对字面文字、代码和公式的实际载荷。围栏均冲突时公开通道回退到原始 TeX。表格中无法直接表示的竖线或多行内容采用制表符分隔。
- `all_blocks`、`all_plain` 与 `html_data` 逐块保持小写字母、与号和分号的来源与顺序。用户输入同名字符不会被全局过滤。列表标记、语言、链接目标、图像说明等按其公开属性计入。这个投影不主张所有外部编辑器都能无损还原格式。
- `html_input` 证明按倒序替换时，后面的展开不会改变前一个切口。标准 HTML 在最后的序列化层仍需要实体转义。源码视图和明确的原文行保留选中拼写。外部应用如何选取 MIME 类型、解释 HTML 和访问附件不属于 Rocq 结论。
