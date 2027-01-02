# Guidance 的单根证明

主命题在 [Root.round_trip](../verification/Root.v)。目标是在相同显示条件下，任意上下文中编辑后的整篇正文与从实际发布载荷重新呈现的文档相同。未编辑的原文仍由原有区间提供。界面测试、调用图和编译成功都不能代替这个等式。

\[
  \operatorname{Decode}(\operatorname{Encode}(C[x])) = C[x].
\]

**当前边界**见[待证项](OPEN_OBLIGATIONS.md)和[可信前提](ASSUMPTIONS.md)。风险等级和归约后的具体成员见[清单](../docs/codec-risks.md)。一个成员可以对应任意多条执行路径。集合大小不能解释为产品缺陷数量。

## 复核

在仓库根目录执行。除构建软件所需的依赖外，需使用匹配的 Clang、LLVM、Python clang.cindex、Rocq Corelib、OCaml 编译器和 rocq-runtime 开发接口。

~~~sh
cmake -S . -B build -G Ninja
cmake --build build --target GuidanceVerify
~~~

目标先用 [verification/run.py](../verification/run.py) 捕获生产映像并归约剩余义务，随后 [check.py](check.py) 从相同源码提取编辑模型，合并编译并独立检查内核项。只完成第一步会产生 `derived`，单根审查仍待执行。需要交互报告时，在同一次映像生成后执行以下命令。

~~~sh
python3 -B formal/check.py --image build/verification --audit build/verification/review
~~~

| 审查记录 | 阅读方式 |
| --- | --- |
| `report/G.json` | 用编号查路径条件、Rocq 公式与编译位置 |
| `report/production.json` 和 `report/callers.json` | 查六个写入接口的实参、结构返回对象、调用点和异常边 |
| `review/root-coverage.json` | 从指定证明沿 `predecessor` 回溯至唯一的根 |
| `review/root-kernel.log` | 与同次构建的 Corelib 基线比较 |
| `review/proofs.html` | 在带 `--audit` 的审查中查看参数、前提、使用者和依赖 |
| `review/bindings.json` 和 `review/manifest.json` | 查提取器读取的源码位置、证明模块、翻译结果和摘要 |

[审查器](audit/root.py) 用 [OCaml 只读插件](audit/proofgraph.ml) 读取核验后的证明项，包括不透明的 `Qed`。只出现于导入、声明类型或未使用的局部绑定不算接入。命名证明和具有证明类型的显式定义都必须从根可达，发现孤立项即退出失败。可达性不能说明调用方满足了前提，也不能把接口证明提升为完整编码正确性。

## 外部契约

本项目将有定义行为的 Clang/LLVM 编译保真、Qt 模型与 Qt 函数、全部确认归属 C/C++ 库的函数（含标准库及内存分配与释放）、TeX 展开与渲染、保存和重开的原样传输作为外部公理。调用方责任和未纳入的实现见[可信前提](ASSUMPTIONS.md)。

## 单次执行如何核验

[剩余义务推导](../verification/Frontier.v) 同步生成判定程序。对给定 ABI 记录可得到本次全部公式的证明，或得到其中一个成员及本次失败的证明。完整应用的所有执行能否映射到该记录类型，仍需独立证明。

[连续记录](../verification/Boundary.v) 从调用指令、实参和返回指令恢复两段调用。[共同根](../verification/Root.v) 对输入、解码出口及比较两端分别核对副本与同一时刻、同一地址的对象。原始对象的差异在投影前另行定位到同一组公式，不能把所有内部字段差异都判作显示变化。该结论量化模型记录，未要求观测器预先给出成功的分段和结论。

## 两个观察时点

[生产适配器](../verification/entry.cpp) 先取得当前正文，再调用 `fileVersion()`。它经过实际的增量、恢复、历史和发布逻辑。`codecDisplay` 用相同的正文载荷、富文本和基准地址调用正文渲染路径。适配器会替换所用编辑器的状态，只允许在隔离的观测实例中使用。

- [一次写回](../verification/Root.v) 从编码实参与解码返回对象分别读取文档。比较原生文档、观测字节和解释器状态时保持三个来源独立。入口或出口缺失、对象错误和执行分歧保留可追踪的失败分支。
- [操作序列](IntentTrace.v) 在同一版本上连接实际输入意图、前序原文、撤销重做、正文与重读结果。审查给出首个分歧，或对各前缀使用相应的编辑结果作为写回基准。
- [区间恢复](RecoveryInputs.v) 以原始位置和存活片段计算边界。结束围栏、空行和整行横线各自拥有不同的物理范围。[最终拼接](RecoveryState.v) 保留可逆的结构前缀和真实载荷。
- [显示投影](DisplayProjection.v) 从实际给出的段落与格式片段生成字符序列，并证明可由该序列恢复段落边界和每个位置的属性。
- [排版](RowGeometry.v) 分别计算同一视觉行的上、下界，并核对已安装的行框。分组注音共用偏移。字体度量和布局输入是否完整采集仍需独立核实。

详见[编译映像与证据范围](../docs/codec-coverage.md)。先前的分项记录保留为历史材料，审查状态以当前生成的根、源码摘要和剩余公式为准。
