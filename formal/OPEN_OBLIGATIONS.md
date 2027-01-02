# 当前证明边界

[共同根](../verification/Root.v) 约束按实际版本写回、装入和显示的一次执行，同时使用 [编辑轨迹](IntentTrace.v) 的每个前缀。单根依赖检查是必要条件。完整应用的剩余成员仍须从生产执行与显示观察的对应关系推出。

| 范围 | 已有证据 | 待证内容 |
| --- | --- | --- |
| 六个 Markdown 写入入口 | 生产调用点反查、结构返回对象转交、实参与正常和异常续点 | 所有上游调用者选择的范围、外部回调和输入生命周期 |
| 原生记录 | 新增写前快照与解码返回后首条指令的独立记录，核对实参、返回值、地址和指令时刻 | 每个生产操作至完整状态历史的覆盖、Qt 属性与模型字段对应、指令保真和未定义行为 |
| 结构与样式 | 编辑前后角色、原文归属、对象、表格、字体请求和行框 | 观察对全部显示差异的区分能力、错误恢复、任意接缝重分词 |
| 业务结论 | [当前风险清单](../docs/codec-risks.md) 来自编译映像上的剩余公式 | 仍有直接关系到源码与显示一致性的义务，不能据此宣称应用闭合 |

TeX 的宏展开、排版和渲染器内部已移到外部契约。早期的数学字形项目不再属于当前待证范围。公式与 Markdown 之间的归属、语法、编辑和写回仍属于当前范围。

下面保留早期版本的历史编号和当时的推导。当前审查以 [README](README.md) 记录的方法为准。

## 历史版本 1:2027-26

按需补齐的结论分为 **18 组**，每一组都可能涉及多个入口。这里按失效方式合并，编号用于追踪。现有工具不能从符号引用判定还有多少函数未证明。详见 [统一模型的前提](UNIFIED.md) 和 [核验方法](README.md)。

## 横线

[RuleKernel](../src/document/rulekernel.h) 确定方向和可编辑边界。[提取器](horizontal.py) 从 Clang 读取两个判断，核对读入、创建、写出、选区、格式恢复和光标分派，产生 RuleProgram。分派的组合由提取器翻译，提取器及 Qt 契约仍在内核之外。

[HorizontalRule.v](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/HorizontalRule.v) 的 `adjacent_cut` 限制所有成功切口，`erase_both` 证明合法横线先于普通空段且两个方向都能删除。`delete_undo` 连接切口、正文拼接、逆操作和重做。`restore_format` 依赖属性比较及设置生效。`caret_target` 只对存在可落点的结果成立。`marker_seams` 与 `remove_marker` 证明单独删除三个连字符的原文计划不会切开代理对或 CRLF，保留两翼，且可逆。`canonical_read` 与 `underline` 区分独立横线和标题下划线。`native_rule` 的绘制结论是每次正文分派仅调用一次布局。

1. **横线的原文归属**。从 [eraseAdjacentRule](../src/editor/writingpage.h) 的一个 U+2029 推出实际授权应覆盖的整行、换行和容器前缀。还须处理非规范拼写、连续横线、带文字的导入块、跨选区剪切和表格边界，并证明拼接后不会意外形成标题或表格。单独删除标记的引理不能直接给出这个结论。
2. **横线显示及历史**。从 [insertRule](../src/editor/editor.h)、[正文读取](../src/document/markdownreader.cpp) 和真实撤销栈推出前后块格式、末尾空段数及光标。单次绘制分派不能证明缩放、分片和脏区叠加后的像素唯一。

## 写入和重开

3. **通知与修订**。[recordNotification](../src/document/edit.h) 和 [recordInput](../src/editor/undohistory.h) 的重入、拆分、属性变化及额外回执必须绑定同一个旧根。见 [BodyProjection](BodyProjection.v)。
4. **输入与粘贴**。[WritingPage](../src/editor/writingpage.h) 的 IME 替换范围、取消、拖放及 HTML 富文本转换要保持意图和载荷。见 [IMEFrame](IMEFrame.v) 与 [PasteInput](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/PasteInput.v)。
5. **定位与授权**。[documentCursorMap](../src/editor/editor.h) 的差异对齐及 [gapAt](../src/document/sourceformat.cpp) 的树更新须正确区分重复文字、隐藏标记、对象序号和表格边界。见 [QtOwnership](QtOwnership.v)。
6. **未改动块与恢复**。[resolve](../src/editor/editedblocks.h)、sameOwner、replaysOwner 要证明现场重导出完整保留本次改动，旧候选和新观察同时错位时仍不会覆盖其他块。见 [RecoveryPublication](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/RecoveryPublication.v)。
7. **定界符竞争**（1:2027-27 进展）。[fresh_seam](DelimiterCompetition.v) 将编辑后重新取得的 MD4C 文本事件、引用定义候选和同宽遮蔽串接入 [actual_priority](SourcePriority.v) 与 [index_correct](DelimiterTrace.v)。在启用回调遮蔽的路径中，公式开头必须有可见字节事件作证。每个投影词元都能定位到原文切片，切片替换可逆。转义奇偶、跨行遮蔽和引用边界另见同文件的局部定理。[公式扫描](../src/document/formulasource.h) 消费遮蔽结果，不再凭裸标点越过后文。[错误行替换及标签折行](../src/document/markdownreader.cpp) 会重新计算遮蔽。仍需独立验证 MD4C 事件生产、UTF-8 字节和 UTF-16 位置映射、HTML 遮蔽与快速路径。完整词法流属于模型，不能据此断言 MD4C 与模型对任意输入给出相同语义。
8. **普通段落、标题和列表**。[BlockWriter](../src/document/markdownblocks.h) 与 [ContainerScope](ContainerScope.v) 之间的缩进、行首字面标记、软硬换行、引用和空段组合需要往返证明。
9. **强调、链接、注音和 CSS**。[编码器](../src/document/markdownwriter.cpp) 的嵌套样式、可读简写、实体及 HTML 需整串反解。见 [AnchorGuard](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/AnchorGuard.v) 和 [HtmlBoundary](HtmlBoundary.v)。
10. **代码**。行内代码、代码块及表格内代码仍需对带样式、跨容器和删除接缝证明实际切口与词法边界一致。见 [CodeIndex](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/CodeIndex.v) 和 [CodeField](CodeField.v)。
11. **公式与图片**。[FormulaCodec](FormulaCodec.v) 和 [TargetCodec](TargetCodec.v) 已有载荷结论。外层作用域、草稿提交、旋转元数据、浮点尺寸及相邻对象实际分组仍需接合。
12. **表格**。[GridHistory](GridHistory.v) 和 [BreakOwnership](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/BreakOwnership.v) 仍需覆盖真实跨格选择、合并拆分、对象混排、相邻表格和尾段归属的组合。
13. **分散选择及历史**。从 [UndoHistory](../src/editor/undohistory.h) 实际合并命令、跨列表和对象移动、撤销后分支及视图切换，推出源码、选区、格式和根同步复原。见 [SparseReplay](SparseReplay.v)。
14. **写盘**。从版本编码接到 [字节读写](../src/storage/byteio.h)、[持久化](../src/storage/durability.cpp) 和冲突恢复。模型中的字符串重开不保证磁盘字节与异常退出恢复。
15. **任意操作序列**。从上一步生产调用的结果重新建立下一步所有条件。现有 [EditClosure](EditClosure.v) 覆盖字符串请求，[UnifiedPairing](UnifiedPairing.v) 要求批次完整消费。

## 其余边界

16. **界面与缓存**。[MarkerPaint](MarkerPaint.v)、[TexFace](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/TexFace.v)、[PixelCache](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/PixelCache.v) 仍需对应真实字体、预编辑、设备裁剪、异步失效以及长文窗口内外的布局和滚动。
17. **编辑器之外**。[应用](../src/app)、[命令行](../src/cli) 以及 [存储](../src/storage) 中的检索、词典、导入导出、迁移和多文件联动，未建立全功能行为规格。
18. **可信边界**。Clang 提取器、手写翻译、C++ 整数及对象生命周期、Qt、MD4C、字体引擎和文件系统均未由项目的 Rocq 内核证明。外部观察需显式列契约。

## 1:2027-26 源码清点

按 [entries.py](entries.py) 静态收集 Linux 原生目标。直接候选包含调用发布方法、Qt 写入或草稿相关的入口，是写入候选的子集。手写证明内搜不到对应的 F_ 名称只是一条复核线索，生成模块也可能直接提取实现。出现名称同样不能证明行为正确。

| 目录 | 函数及回调体 | 写入候选 | 直接候选 | 写入候选中未按 F_ 名直接引用 |
| --- | ---: | ---: | ---: | ---: |
| editor | 2766 | 659 | 187 | 642 |
| document | 1171 | 87 | 50 | 84 |
| app | 478 | 160 | 4 | 160 |
| storage | 357 | 15 | 3 | 15 |
| cli | 54 | 6 | 6 | 6 |
| 合计 | 4826 | 927 | 250 | 907 |
