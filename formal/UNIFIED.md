# 从 Qt 通知到原文和重开

> 这是历史推导记录。当前主命题、接入条件与审查范围见 [README](README.md)。

当前报告入口是 [IntentTrace.from_open](IntentTrace.v)，具体解码见 [OwnerView.from_open](OwnerView.v)，通用轨迹见 [TransferClosure.from_open](TransferClosure.v)，范围和核验方法见 [ASSUMPTIONS.md](ASSUMPTIONS.md)。**结论只在下列契约下成立。** 单对象恢复、单列删除和多处写入各有一条组合定理。三条路径共用原文索引、UTF-16 切口和重开语法。真实 Qt 事件归属、编辑意图到编码结果的保真性、各入口的分流仍有独立证明义务。

## 本轮目标

本轮以编辑后的逻辑内容 `D′` 为起点，目标是 `Decode(Encode(D′)) = D′`。规范域、插入接缝和首个分歧见 [ASSUMPTIONS.md](ASSUMPTIONS.md)。例如，编辑动作本身若已把代码移到普通段落，忠实地重新打开这个错误结果仍可满足往返等式。[IntentTrace](IntentTrace.v) 增加了操作前声明的检查。声明只删除段落分隔符时，幸存字符若改变代码归属会得到 `Effect` 分歧。所有原生命令都能正确产生声明这一点尚未证明。

## 要证明的整体性质

对每个已发布版本，把它的原文、正文每个位置的归属、活动选区、输入及历史放在同一关系中。对每次原生调用，从旧关系与调用实参推出下列事实。

1. 每个改变的正文区间来自哪次输入，原文切口是否包括整对标记。保留位置不能被新输入冒领。
2. 每个改动块内所有写入一起作用后，重读的内容、对象载荷、结构和格式满足这次输入的意图。所有未获授权的原文区间逐个 UTF-16 单元保持。
3. 新版本使用新上下文重算定界符。可见结果与从新原文独立打开一致。写回后的版本重新满足第一步所需的归属关系，因而可以对调用序列归纳。

目前第 3 步在字符串模型里可以归纳。对实际 Qt 操作，前两步还不足以建立下一次调用所需的全部不变量。下文中“行”均指物理行或 Qt 块，不指屏幕自动折行。

## 操作序列和属性

[SemanticProjection.at_every_action](SemanticProjection.v) 在每个操作边界取得当前观察。上一份观察由同一序列前缀确定。一次命令可以有零次或多次通知。通知只观察正文单元，不能据此认定段落属性、对象和表格相同。即使通知遗漏或位置错误，局部旧拼写的复用条件仍然成立。

[AuthoredFormat](AuthoredFormat.v) 将参与比较的属性保留为带存在标记和长度的字段，区分缺失和空载荷。[SemanticChange](SemanticChange.v) 比较覆盖每个位置的属性，允许格式片段重新分段。[StructuralIntent](StructuralIntent.v) 按命令前的归属取得原文范围。写入时独立解析该片段，不能直接把操作前的正文当成解析结果。发生冲突时使用现场输出，原文两翼和逆操作由切口定理约束。

这些结论需要实际取得完整观察。字段值指 Qt 返回并按当前模式规范化的值。它们不能证明 Qt 总能报告用户意图，也不能替任意编码器证明输出保真。[checked_offer](SemanticProjection.v) 已取消通用候选仅因字符串相同便可通过的推导出口。实际使用的同一串必须通过重读，未取得证据的导出进入后续恢复。

## 普通通知序列

[BodyProjection.index_at_every_callback](BodyProjection.v) 是普通通知序列的组合入口。每次回调都用此前各步的结果确定旧正文。区间内任何数量的位置都可以变化。Qt 必须如实报告受影响区间以外保持不变的正文。这里的结论对各个分支分别陈述，不能把最外层只有一个契约理解成整套编辑器只剩一个待证条件。

| 步骤 | 已消除的前提 | 仍然需要的证据 |
| --- | --- | --- |
| [局部读取](../src/editor/textunits.h#L45) → [bounded_equals_bulk](QtSlices.v#L72) | 局部和完整读取都对收集结束后的原始单元序列执行一次相同转换。无需再假设块内部已规范化。 | Qt 的块、字符和真实文档切片对应。 |
| [shape 与 restrict_shape](NativeEnvelope.v) | 由接收的通知推出共同后缀、两侧虚拟末尾标记和缩窄宽度。 | 负值、过期和范围非法进入各自的处理分支。 |
| [actual_envelope](NativeEnvelope.v#L173) | 由实际两翼的逐位置比较确定附加编辑。两翼有修改时，先重放中心再分别重放两翼。 | 属性变化是否伴随足够的通知还需单独核验。 |
| [signal_to_reopen](SignalRecovery.v) | 通知值归一化、附加修改、预写候选和单列写入按实际判定衔接。 | 必须区分收窄未命中、多列、额外回执和单列命中。对多列成立的是正文重建，不能直接推出多列原文写回正确。 |
| [at_every_callback 和 typed_history](SignalHistory.v) | 整个有限普通通知序列以此前的文档为基线。成功前缀不能自行选择一个更有利的旧文档。 | 原生句柄、传入根和旧镜像需绑定同一版本。 |
| [native_to_visible 和 no_inverse](BodyProjection.v) | 正文索引与实际片段读取、替换及区间长度交换。 | 正文中的换行不能反推出原始表格边界，仍需保留原生框架观察。 |

## 单对象恢复入口

[RecoveryEnd.notification_whole](RecoveryEnd.v#L51) 处理完整基线上的一次普通单对象替换。输入包含 Qt 区间和原始块、旧原文、引用环境、正文列宽观察、原版本的对象序列、候选读窗及现场片段。模型根据输入所在列和扫描顺序计算对象及起止位置。它不要求调用方给出选中的词法片段、正确切口、已裁好的片段、正确输出字符串，或先断言全部候选都失败。

1. [ObservedRecovery.at_point_exact](ObservedRecovery.v) 和 `resolved_iff` 从列位置反推词法分解。数学对象与图片按一列处理。按原始对象序号检查载荷，普通正文的列数仍由导入观察提供。
2. [TotalRecovery.bound_delivery](TotalRecovery.v#L23) 从 Qt 行读取、授权切口与重新选择的片段推出两个分支共有的原文保护范围。
3. [WholeGap.total_delivery](WholeGap.v#L52) 将包含隐藏标记的整个授权区间与内部实际选区分开。命中候选时，其读窗中的文字与块语义必须匹配。没有命中时，取实际片段的交集并保留内部切口以外的内容。两次拼接与一次直接替换等价。
4. [RecoveryEnd.committed](RecoveryEnd.v#L34) 对两个方向的选区和任意存储切分给出落盘模型、窗口与重开一致性。`writable` 是结论内的条件，表示实际写入需要通过已有的边界与容量策略。调用方不应把它误读成所有调用都能成功。
5. [StructuralRoute.structural_iff](StructuralRoute.v) 约束独立结构路径。没有可用计划或原文片段无法完整分区时，[reconcileWritten](../src/editor/editor.h#L11250) 不给出快速写入结果。现有保存流程继续尝试块写入和通用恢复。通用路径上的 [structuralSpelling](../src/editor/editor.h#L11300) 要求重新解析与当前完整投影匹配，才把旧记录当作候选交给原有授权检查。它不创建新授权，也不增加最终保存的失败分支。

这里仍然要求原始 Qt 通知及旧根符合契约，收窄后两翼保持，且对象槽位解析成功。定理覆盖单次单对象替换，不能替代分散选区、历史和通知重入的全部精化。可选分支通过回读比较时证明的是给定读窗与比较属性下的等价性。要提升到文件级意图一致，还需要证明局部上下文充分、Qt 属性取值完整以及现场编码器保真。

## 恢复写入的推导

原文位置和写回内容分别从两个版本取得。前者由基线上的对象序号和语义记录确定，后者由已修改的 Qt 片段产生。这两个版本不能互相代替。

| 原来的自由条件 | 生产路径 | 可核验的推导 |
| --- | --- | --- |
| 重新导出可以缺失，缺失时选中已拒绝记录 | [reconcileWritten](../src/editor/editor.h#L11250) 先完整划分所有权，再逐块重读，冲突块直接调用实时 `writeOwner`，重建时沿用同一份计划 | [never_reuse_rejected](RecoveryTotal.v) 证明一个冲突足以使批次选择重建，且该序号最终使用现场值。[fallback_repaired](FrozenPairing.v) 对任意旧提议成立。 |
| 窄区间的提议均失败后选中第一项 | [bodyGapSpelling](../src/editor/editor.h#L10799) 将历史拼写也作为候选。穷尽后从 [liveGapSource](../src/editor/editor.h#L10767) 读取实际范围 | [choose_exact](RecoveryTotal.v) 只允许首个通过完整比较的值或现场序列化结果。[live_slice](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/RecoveryBridge.v) 用 [exact_fragments](CellSpelling.v) 证明裁剪后的每个单元保留对应属性。 |
| 总列数可以冒充对象身份 | [bindObjects](../src/editor/bodyowners.h#L30) 在导入或换基线时保存每个对象的属性。[documentCursorMap](../src/editor/editor.h#L2213) 按出现次序划分文本差异区间，[sameObject](../src/editor/bodyowners.h#L307) 检查种类、载荷、图片说明、标题、逻辑尺寸、旋转来源和公式显示模式 | [original_ordinal](RecoveryTotal.v) 和 [object_at_iff](ObjectBinding.v) 给出配对成功的充要条件。缺少对应项时不为该对象借用相邻位置。 |
| 载荷可由调用者独立选择 | [writeInlineSlice](../src/document/markdownwriter.cpp#L372) 裁剪实际片段后使用统一行内写入器 | [projected_recovery](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/RecoveryBridge.v) 从基线序号获得旧切口，从新片段取得待编码的单元。被拒绝的提议不再决定载荷。[recovered_formula](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/RecoveryBridge.v) 从新片段取得单个无外层包装公式的完整写出串，直接反解出原始 TeX 和显示模式。 |

[recover_occurrence](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/UnifiedRecovery.v#L14) 把以上的序号、片段区间、普通 Qt 通知、合法写入及重开接成一条定理。调用者仍提供解析环境、对象观察、投影列数、运行时格式、容量以及编码函数。它要求当前处于候选均未通过的分支，且实际通知的区间与片段流相符。源码坐标和最终字符串由模型计算。

[write_version](OwnerVersions.v) 把按块合并、现场重写、实际提交、版本归属与重解析接到一起。具体输入、结论和边界见[写回路径的接合](PROGRESS.md#写回路径的接合)。较早的 [recovered_publication](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/RecoveryPublication.v) 仍可用于分析给定编码函数的剩余义务，不能代替对生产分支的说明。

## 单列删除的推导

主入口是 [OccurrenceClosure.erase_occurrence](OccurrenceClosure.v#L186)。设旧词法流为 `pre ++ t :: post`，对象在正文中占一列。记 `rawSize` 为词法片段原文的 UTF-16 总长度。得出的两个切口为 `rawSize pre` 和 `rawSize (pre ++ [t])`。在这些前提下，无需传入正确切口、已成功的查找结果、删除后的原文或重开画面。

| 由谁提供输入 | 定理 | 可供下一步直接使用的结论 |
| --- | --- | --- |
| 实际 Qt 块及报告宽度，允许两翼和两个末尾标记 | [real_capture](NotificationFrame.v)、[qt_to_gap](QtOwnership.v#L149) → [read_and_bind](NotificationPairing.v#L17) | 裁掉虚拟末尾后的正文替换重建新视图。完整旧版本上的输入空隙由保留段推导，归属与本次替换一致。 |
| 原始串、引用环境、各词法项的列数 | [earlier_edge、later_edge、total_single](OccurrenceClosure.v#L85) → [cut_complete](ReceiptCut.v#L71) | 左右保留列均在选中项之外，隐藏项不占列。查找必定产生完整区间。 |
| 两条推导给出的同一正文位置 | [qt_columns](ReceiptCut.v#L93)、[object_mapping](NotificationPairing.v#L64) → [single_occurrence](NotificationPairing.v#L78) | 拼接结果严格等于之前的原文、写入内容、之后的原文三者相连。逆拼接恢复原文。 |
| 确认过的切口和 UTF-16 边界 | [deletion_room](OccurrenceClosure.v#L171)、[write_bridge](UnifiedClosure.v#L23) → [notification_to_reopen](UnifiedClosure.v#L50) | 删除的写入内容为空，容量条件由旧长度推出。原文、窗口、存储切片的重读串和重开模型一致。 |
| 得到的新串和旧缓存 | [reparse_document](UnifiedPairing.v#L28)、[local_equals_reopened](EditClosure.v#L84) | 按新串重新决定容器、围栏、定义域、词法项和损坏区域。允许未改动的字符在新上下文中改变语法角色。 |

上表表示逻辑组合方向。逐项核对引用时以依赖图为准。这里的逆拼接在源码上恢复被替换的区间，真实撤销栈、历史命令合并和重入次序需要独立精化。

### 单列删除定理的 14 个显式前提

| 序号 | 前提 | 仍需落实的来源 |
| --- | --- | --- |
| 1 | 旧正文长度等于投影总列数 | 从实际导入和版本绑定推出各行内容。长度相等不足以推出逐列身份。 |
| 2、3 | 旧、新正文分别具有指定的两翼、一个被删列与剩余尾部 | 实际通知的形状。拆分的 IME 输入与分散选区需要多段形式。 |
| 4 至 6 | 新旧正文及旧原文满足容量上限 | 由 Qt 的带符号长度、容器大小和本次修订推导。 |
| 7、8 | 当通知含旧或新虚拟末尾标记时，其外侧尾部长度为零 | Qt 通知边界契约。 |
| 9、10 | 通知外原样保留，缩窄时两翼读数一致 | 需要旧版本镜像、读取句柄与同一次投递绑定。相同文本的格式或对象变化还需要语义观察。 |
| 11 至 13 | 分词中确有该次出现、它占一列、前缀列数恰好到达本次删除位置 | 从实际文档、引用环境、遮蔽、MD4C 回调和 Qt 片段推出。当前 `count` 是外部函数，词法结果按所给内联作用域计算。 |
| 14 | 两端都是合法 UTF-16 和换行边界 | 从实际分词和编辑边界证明，尤其是代理对和 CRLF。 |

这些是定理的显式逻辑前提。即使全部成立，还要证明 [Editor::describeBodyInput](../src/editor/editor.h#L9376) 确实采取相应动作。[writeParagraph](../src/editor/editor.h#L9271) 还检查非空剩余段落、旧投影、块类型和重新导入结果等条件，部分操作会进入其他写入入口。

## 多处修改与提交

[bound_to_original](QtOwnership.v#L68) 对有序保留段流中每个成功绑定给出两侧原始位置，允许重复正文。原生 [gapAt](../src/document/sourceformat.cpp#L729) 还依赖 B+ 树摘要、延迟位移和左右查找的有效性。从树的实际更新到有序保留段流的等价性尚未在此处消除。

[all_edits 与 assembly_exact](OwnerReplay.v#L89) 在给定范围内双向刻画按旧坐标合并的局部写入，覆盖零宽插入和同一块内多处修改。[commit_and_repair](FrozenPairing.v#L39) 把 `freezeLoop` 的输出接到 `spellFrozen`、原文逐位置保持、合并结果和全局重新配对。它的两个前提是冻结成功及实际拼写成功。它没有证明任意原生操作必然产生正确的拥有者列表和写入值。

[replay_batches](UnifiedPairing.v#L110) 对任意批次序列比较更新帧与重开帧。该批次解释器只应用完整消费的批次，不能据此推断生产中的失败恢复、历史或保存策略。

## 反例族与剩余前提

- [equal_totals_different_owner](OccurrenceClosure.v#L240) 仍证明相同总列数不足以指定原文切口。现在对象序号和元数据也是证据。若整条观察流同时漏掉一项并误增了另一项，仍需证明原始扫描和 Qt 观察一致。普通文字及隐藏标记的对应也需要独立证明。
- [two_consistent_writes](UnifiedClosure.v#L98) 仍证明重开一致无法单独排除写错内容。现已将恢复分支的编码输入限制为当前被选中的真实片段。对于完整块，[residual](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/RecoveryPublication.v#L50) 给出剩余义务的充要条件。被拒绝候选切换到现场导出后，必须证明该内容能够经过实际读取器还原原来的语义。
- 先前回读失败时可重新选中旧候选的决定已经从冲突分支移除。重新导出与旧字符串相同仍有可能，因为序列化本身可能丢信息。选择来源正确并不蕴含导出器无损。当前没有用新增保存失败分支替代恢复。

## C++ 仍需接合的边界

- [recordNotification](../src/document/edit.h#L343) 和 [UndoHistory::recordInput](../src/editor/undohistory.h#L1182) 有投影、拆分、额外回执及恢复路径。普通通知的证明不能替代这些分支。回执覆盖范围需要和同一旧根、同一修订关联。
- [documentCursorMap](../src/editor/editor.h#L2213) 在对象之间使用文字差异对齐。仍需证明普通文字、隐藏标记、表格边界和重复段落不会在映射时换位。
- [sameOwner](../src/editor/editor.h#L10559) 的证明以块角色和行内属性的观察值为输入。仍需证明属性提取完整，尤其是图片、公式、引用、列表、表格布局及纯 Markdown 模式的属性取舍。
- [replaysOwner](../src/editor/editor.h#L10570) 对局部块重读。跨段围栏、远端引用定义和遮蔽条件要求证明局部上下文等价于全局上下文。[EditedBlocks::resolve](../src/editor/editedblocks.h#L39) 对列表、引用等情况有独立分流。
- `freshlyPaired` 给出仓库语法中的重新派生与显示一致性。按[当前公理](ASSUMPTIONS.md#可信边界)信任 Qt 模型、Qt 函数和 Clang/LLVM 对有定义行为的编译保真。Guidance 的分词、片段和偏移映射以及项目自己的提取器仍需核验。

## 完整字串的解码次序

[ObjectStream.all_payloads](ObjectStream.v) 以任意顺序拼接公式和 Markdown 图片。解码器只接收引用环境和一份连续原文。它从空的前文状态开始，按实际消费的原文继续扫描。[full_stream](ObjectStream.v) 同时给出每个原始片段和对象键。[unambiguous](ObjectStream.v) 推出两组输入若写出同一串，就不能读回两组不同的规范化载荷。个别外部属性如旋转角转换成标题记录的过程仍在此模型之外。

1. 在未消费的第一个原文位置，[nextToken](SourceMarkup.v) 通过 [leading](../src/document/inlinekernel.h) 决定词法分支。每个对象必须对任意后缀、前一字符和引用环境消费自己的全部字串并停止。[factor](ObjectStream.v) 从单个对象推到整个序列，保留未消费的后缀。
2. 对公式，先用原文匹配开头与首个有效结尾。普通形式有美元、反斜杠两种围栏，各有带填充的候选。四种都失败时，旧版会重用已经失败的美元形式。[formulaText](../src/document/markdownwriter.cpp) 现在调用 [Payload::protect](../src/document/formulasource.h)。需要隔离的源码也走相同的编码路径。受保护形式在美元围栏内使用保留前缀 `:guidance-tex-v1:`、逐单元转义的内容和尾部冒号。普通 TeX 不做实体解码，受保护内容只解码一层。输入自身以保留前缀开始时，写入端会再次保护整个输入。
3. [FormulaCodec.full_round_trip](FormulaCodec.v) 对任意原始载荷、显示模式、独立排版和额外保护决定，推出解析结果恰为原 TeX 与显示模式。旧的 `available` 和非空白前提均已消除。新保护语法是 Guidance 的扩展。第三方阅读器不保证能显示它，已有文件中手工写出的同形保留串也会按扩展解释。
4. 对链接和图片，[splitTarget](SourceMarkup.v) 在解码实体之前分开路径和标题。[attribute_round_trip](AttributeCodec.v) 证明原始实体拼写不会经历二次解码。[image_round_trip](TargetCodec.v) 直接把完整图片原文和任意后缀传给分派器，推出路径、说明、标题和尺寸。空路径也有独立的角括号形式。正文和存储层均复用 [imageAttributes](../src/document/markdownreader.cpp) 读取图片属性。
5. [recover_in_stream](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/RecoveryStream.v) 把恢复时的真实裁剪片段、旧区间替换、整串重读和逆操作合在一起。前后两翼均可为任意公式与图片序列。仍要求旧区间已授权、所有提议已被拒绝且新裁剪区只有一个无外层格式的公式。

这条链单独处理公式和图片。下节将行内代码接入同一解码过程。链接内部的顺序见下节，强调、段落、列表、表格和跨块上下文仍须各自证明顺序和解码保真。公式草稿的快捷键关闭另由 [dollar_is_data](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/FormulaDraft.v) 约束。未持有对应开启符或仍在未闭合的 TeX 组内时，不得把美元按键当成提交。Qt 是否交付正确的输入事件及是否保留每个单元仍属于外部观察。

## 链接内的对象与解码顺序

[AnchorGuard.round_trip](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/AnchorGuard.v) 的输入是链接目标、标题、引用环境和标签内的逻辑序列。序列里的文字单元可以与行内代码、公式和图片任意交替。调用者不提供方括号位置、内层对象长度、解码结果或“内层没有破坏外层”这一条件。外层读回结果同时包含目标、标题、内部文字和对象载荷。

1. [InlineWriter::link](../src/document/markdownwriter.cpp) 在切换链接时只写一次外层括号，不再扫描并改写内部已经编码的括号。空目标、没有链接、目标相同而标题不同是三个需要区分的情形。[switch_exact](AnchorSeries.v) 约束分组条件。[literal_bang](AnchorSeries.v) 证明前面的字面感叹号不能把新链接变成图片。
2. [AnchorGuard](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/AnchorGuard.v) 将 C++ 对各分隔字符的检测转换成每个输入单元的保护条件。其他环境判断可以要求额外保护。[AnchorObjects](AnchorObjects.v) 分别处理公式、代码、内嵌图片。内嵌图片有自己的标签和目标，整个图片作为一个成分参与外层定位。完整代码段只在自己的边界内消费反引号。
3. [AnchorUnit.encoded_unit](AnchorUnit.v) 证明每个已编码文字单元恰好恢复原字符。外层解析器先读到自己拥有的标签、目标和标题，再把原始标签送入内部解析器。实体产生的字符不再参加词法分派。[complete_link](AnchorStream.v) 从整串链接进入这一过程，[unique_link](AnchorStream.v) 证明相同写出串不可能对应不同的目标、标题或标签内容。
4. [AnchorSeries.replace_links](AnchorSeries.v) 对同一串中任意连续的完整链接作替换，重新读取整串后检查两翼不变，并验证逆操作恢复旧串。它的边界单位是已完成分组的链接。

普通标签共用 [ReadableLabel](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/ReadableLabel.v) 的编码。`in_any_scope` 允许任意引用环境。[HtmlSequence](HtmlSequence.v) 与 [ReadingWire](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/ReadingWire.v) 分别约束嵌套样式和注音，涉及真实回调、组合边界及仍需满足的前提见[本轮推导](PROGRESS.md)。源码菜单复用点击得到的区间，实际坐标命中仍是外部观察。

## 行内代码与围栏代码

[CodeStream.complete_stream](CodeStream.v) 扩展到任意顺序的行内代码、公式和图片。[unique_order](CodeStream.v) 证明两组输入如果写出相同的完整字符串，它们的逻辑内容及顺序必然相同。该命题以合并相同样式后的逻辑片段为输入，不从 Qt 的物理字体片段数反推代码段数量。

- [InlineCode::write](../src/document/inlinecode.h) 在未保护的内容中选用一枚或两枚反引号。遇到连续反引号、换行、保留前缀或外层单元格和链接的冲突字符，先保护载荷。只有完整代码段使用 `:guidance-code-v1:` 前缀和尾部冒号时才解码实体。普通代码里的实体保持字面含义。只在两端各有 ASCII 空格且整段并非全是 ASCII 空格时去掉一层填充。[recover_body](CodePayload.v) 证明先去掉填充再解码的结果。
- [code_round_trip](CodeSpan.v) 不把闭合位置当成参数。它证明正文中没有同宽反引号串，解析器一直走到输出边界，并由 `nextToken` 得出 `CodeRun` 的实际内容。它要求后缀不延长闭合串。[read_one](CodeStream.v) 消除这个前提，两个代码段相邻时写入空注释，读回时不产生正文。[stitch_assoc](CodeStream.v) 证明从左追加与从右组合等价。
- [replace_interval](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/CodeSeam.v) 把两侧分隔符纳入待替换区间。即使新内容为空，也要重新计算留下的两翼之间是否需要分隔。[exposed_deletion](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/CodeIndex.v) 从完整混排原文推导两个端点，证明删除后顺序正确，撤销后原文完全相同。[codeSeam](../src/editor/editor.h) 只在两个独立代码段实际相接时插入空注释，删除同一段内部的字符不应插入标记。此处仍需证明 C++ 光标映射与词法投影对全部跨行、跨容器输入产生相同的代码段端点，并证明具体写入授权包含应重建的接缝。
- [BlockCodec.full_block](BlockCodec.v) 从独立围栏块的完整字串恢复围栏种类、语言和所有正文单元，[reopen_after_edit](BlockCodec.v) 进一步连接编辑序列、持久化切分和重新打开。[CodeCell.field_round_trip](CodeCell.v) 与 [CodeField.field_display](CodeField.v) 从未附额外 CSS 的代码单元格写出串还原语言和代码内容，并验证字段的显示操作与归属。附加 CSS、所在行的列切分和真实 MD4C 回调仍有单独的证明义务。

## Qt 观察与编码器的边界

同一次操作必须把输入语义、实际观察、写回的原文版本和重读内容串联起来。正文和原文在导入时一起丢掉行内代码，重开仍会一致。因而只证明独立编码器的往返性质不足以证明这次编辑正确。[统一入口](TransferClosure.v) 约束一个版本序列，[ClipboardReceipt](ClipboardReceipt.v) 对读到的实际代码区间逐位置核对，[ClipboardOrigin](ClipboardOrigin.v) 在同一端点上取后续复制的内容。观察与重读不符时只能得到分歧证据。详细条件见 [TRANSFER.md](TRANSFER.md)。

| 生产路径 | 已经推出的结论 | 仍需核验 |
| --- | --- | --- |
| [Placement](../src/document/markdown.h) 与 [imageMarkup](../src/document/markdownwriter.cpp) | 拖拽以视图缩放还原逻辑像素，编辑框和写入器优先读取适配前尺寸。单独指定宽度时不写入推算高度。整数尺寸由 [widthFor 和 heightFor](../src/document/imagelabelkernel.h) 决定。 | 浮点转整、设备缩放、格式来源和 Qt 返回的值仍是外部观察。 |
| [imageDigits](../src/document/markdownwriter.cpp) 与 [ImageLabel](../src/document/imagelabel.h) | [print_correct](ImageNumber.v) 从除法和余数证明逆序插入数字与正序读回互逆。[emitted_axes](ImageNumber.v) 证明对任意观测整数，四位数足以写出合法尺寸。不存在需要调用方提供的十进制字串或尺寸上界。 | 未指定、仅宽度、双轴尺寸和富文本自动尺寸的语义各不相同。读回只承诺规范化后的值。 |
| [LinkText::encode](../src/document/linktext.h)、实体解码与后缀识别 | [encoded_label](ImageNumber.v) 证明任意说明文字与结构后缀可分，包括本身长得像尺寸的文字。正文和表格语法分开构造，实体解码出的竖线及分号不启动尺寸字段。 | 使用仓库的源字符串解码模型。MD4C 提供的文本事件是否保持这些边界需要独立核验。 |
| [readLink](SourceMarkup.v)、[Location::close](../src/document/location.h) 与 [object_at_iff](ObjectBinding.v) | [encoded_occurrence](ImageSpelling.v) 求出左右方括号、目标右括号和对象完整范围，并证明任意替换及逆操作。任意第二份观察只有在数量、对应序号的对象键及切口一致时才能命中。 | [admitted](TargetCodec.v) 已对编码器生成的目标消除此语法前提。[image_round_trip](TargetCodec.v) 给出原始路径和标题。 |

[同一对象的比较](RecoveryTotal.v) 还包含原图、旋转角和逻辑尺寸。实际图像标题与旋转信息分开存放。[ImageRecord](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/ImageRecord.v) 约束新写出记录的字段和转义。第三方旧记录及角度的十进制浮点接口另计。若两份错误观察恰好一致，以上结论不保证能分辨用户原意。

## 高亮范围和视觉行

[Formatting::selectedFragments](../src/editor/formatting.h) 从每个已投影的文档选区与片段求交。[visited_iff](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/InkRange.v) 给出访问位置的充要条件。[dispatched_ranges](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/InkRange.v) 接入字体分段和实际光标格式命令，对分散的多个选区，任一受影响位置都有一个对应的获准片段作证。[identical_slice](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/InkRange.v) 连接序列化范围和格式操作的截取结果。这些定理从投影后的选区开始，尚未从原始鼠标事件推出投影正确。

正文的原生底色由 Qt 绘制。[mixed_row](MarkerPaint.v) 约束独立的代码块背景通道。普通行不会继承上一段代码的补色。跨行文字高亮的额外留白按 [HighlightBands](../src/editor/highlightbands.h) 的现场视觉行收集，公式和图片行保持原生高度。[HighlightLayout.aligned](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/HighlightLayout.v) 从最高文字行及上下空间推出补齐的高度。[StrokeCoverage.output_iff](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/StrokeCoverage.v) 核对装饰线合并前后的颜色覆盖。[PreeditObject.measured](PreeditObject.v) 检查预输入期间的对象位置。Qt 实际字形、像素和合成结果另需界面复核。

## 数学字形的作用域

[TexFace.v](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/TexFace.v) 从 [texfacekernel.h](../src/document/texfacekernel.h) 的生产表达式出发，检查文字组、字号和字体的不同作用域。[parseText](../src/document/texextensions.cpp#L171) 只在文字作用域改变 `textFace`，遇到美元符号或反斜杠圆括号后把原数学样式传给子解析器。`nested_math` 对任意层数的文字组和文字字体指令证明，数学字母与数字恢复数学样式，显式数学字体得到保留。数学字体判定与缓存版本调整不改写用户的 LaTeX。该定理止于字体选择，未证明实际字形路径或像素。

## 列表绘制的边界

[drawRichText](../src/editor/monopaint.h#L32) 将正文、标记、额外选区和输入法光标交给同一原生布局。没有从正文裁走的编号区域，也没有额外的标记平移。仅在处理点击时通过 [ListGutter](../src/editor/viewportflow.h#L38) 计算区域。[Qt 6.12.1 的布局实现](https://github.com/qt/qtbase/blob/v6.12.1/src/gui/text/qtextdocumentlayout.cpp#L1954-L1982) 在分派标记种类之前已经考虑了首行与字体的上升高度差。

[MarkerPaint.v](MarkerPaint.v) 的 `single_presentation`、`visits_once`、`leaf_presentation` 分别证明一次正文调用、单次遍历可见叶子以及非空叶绘制的分派语义。[reopened_presentation](MarkerPaint.v) 将这一调用与任意模型编辑序列的重开帧衔接。图像包装器须遵守单次回调契约。Qt 的几何测量、设备裁剪和实际像素不属于此结论。字体与列表绘制相互独立，相关证明可从报告的绘制入口查阅。

## 如何查看每条定理

在原仓库执行 `python3 -B formal/check.py --audit /tmp/guidance-proof-audit`。常规核验完成后，单独进程使用 OCaml、ocamlfind 及 Rocq 开发接口读取已编译的类型和证明项。该步骤不运行程序或样例。

`proofs.html` 支持按定理名、前提和结论检索，以及正反向追溯。`derivation.csv` 按依赖顺序排列，先列被用到的定理，再列调用它的证明。`proofs.json` 保留全部项目常量的直接类型和证明体引用。报告采用 .glob 中的命名证明条目，跨越中间定义追溯到下一条命名证明。前提栏拆解顶层 Prop 参数并展开顶层 let，另列全称参数和函数类型。完整声明保留量词、分支及嵌套条件。命名证明的引用关系只能说明该证明实际使用了哪些常量，不能证明外部实参满足条件。未被所选入口引用的定理可能属于另一条独立性质。
