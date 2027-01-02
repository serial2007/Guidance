# Guidance 编解码证明与剩余义务

目标是对任意内容和上下文证明 \(\operatorname{Decode}(\operatorname{Encode}(C[x]))=C[x]\)。集合 \(G\) 记录固定构建还需证明的子命题。**生成集合、证明集合覆盖重放差异、证明所有子命题成立是三个不同的结果。** 当前产品正确性开放。

## 运行和读取

Linux 上需要项目编译依赖、Ninja、Python 3.11 以上、pkg-config、Clang、匹配的 LLVM 开发工具和 Rocq Corelib。当前验证工具使用 LLVM 23 的插件和分支指令接口。

~~~sh
cmake -S . -B build -G Ninja
cmake --build build --target GuidanceVerify
~~~

核验不调用 CTest。独立的生产构建在 build/verification。先检查 verification.json 中的 status 为 derived。准备运行库位码可在 Linux x86-64 上额外运行 python3 -B verification/providers.py。它只准备 GCC 静态初始化和 glibc 退出登记实现。没有运行库位码时，相应调用显式停止。严格模式 python3 -B verification/run.py --require-closed 在产品证明未完成时返回 2。

| 产物 | 含义 |
|---|---|
| report/G.json | 成员编号、Rocq 归约的命题原文、调用位置、控制流及 SSA 依赖 |
| report/Generated.v | 本次构建的证明项和集合定义 |
| report/NativeCodec.v | 实际指令映像、虚表、Qt 约束字段和独立核对结果 |
| report/ir.jsonl.gz | 以 pc 为键的指令、操作数、位置和转换结果 |
| GuidanceObserved | 仅供显式观测会话使用的独立构建 |
| report/production.json | 不使用验证宏的生产 AST、ABI 实参位置、写出循环的分支和参数交接 |
| report/observation.json | 原生入口、ABI 实参序号、返回位置、未插入观测的运行库函数 |
| report/qt-contracts.json | Qt 接口归属和调用点 |
| report/boundaries.json | 当前无法翻译的指令，实际到达时导致相应区间义务失败 |
| report/units.json | 生产链接使用的对象、源命令和同一编译过程的两次位码快照 |
| report/erasure.json | 独立回读的指令观测点、控制操作数及移除探针后的模块比较 |
| report/manifest.json | 生产输入、构建版本和输出摘要 |
| report/kernel.log | 独立内核核验的可信上下文 |

## 如何从总命题得到 G

1. [提取入口](../verification/entry.cpp) 单独编译，提取器只链接该入口的定义。生产源文件的编译命令由 CMake 启动器记录。[编译插件](../verification/capture-pass.cpp) 在同一次编译的优化前和生成机器码前各保留一份位码。证明从前一份位码做寄存器提升后开始。先冻结输入，再调用生产 Markdown::write 和 importBody，然后将快照和解码文档交给生产比较器。保存、重开作为传输层外部定理，编码器和解码器直接共享同一份载荷。验证器不进入文件系统保存和窗口重开逻辑。
2. [提取器](../verification/lower.cpp) 按编译结果读取实际程序。[前端](../verification/frontier.py) 从返回值回溯定义，沿分支、PHI 和正常续点构造控制表达式。结构返回对象及读写两边的实参来自同一份 SSA。handoff 由内核直接核对映像中的寄存器。无法唯一确定交接关系时停止生成。
3. [Replay.v](../verification/Replay.v) 从入口内存计算寄存器、栈和执行顺序。事件只携带外部响应和按地址记录的文档观测。不存在可填入的最终比较布尔值、分支选择或解码结果。重放在实际调用的正常续点读取载荷及对象。缺少输入、外部响应或输出观测会产生定义域义务。每段必须达到下一个调用位置；调用下的所有递归、异常以及未实现指令都包含在段内。记录长度由实际执行提供，不固定循环次数。
4. [Frontier.v](../verification/Frontier.v) 用等式传递、条件分支消去和比较结果的反射规则组合证明。已知真的常量分支直接消去，拒绝路径保留路径条件。必须分别证明输入和快照吻合、比较器实际看到了重开的对象，以及接受确实能推出这两个对象相等。程序成功返回本身不能证明最后一项。
5. [NativeTrace.v](../verification/NativeTrace.v) 按编译得出的操作区间查找首次不同。检查实际指令序号和条件操作数，模型仍独立计算控制流。原生观测、模型重放和 Qt 语义对象存储分别建模。三者之间的对应均须证明。
6. [Boundary.v](../verification/Boundary.v) 从 ABI 实参取得对象地址，对任意长度的有限源状态序列归纳，证明投影保留入口和返回位置的对象读取结果。允许缺少观测器、调用中断和不可重放的记录。没有正常返回的激活没有出口值。
7. Rocq 在符号输入上归约证明项，生成 ids 和逐项公式。Python 只转录归约结果并关联源位置。restricted a P 表示当先前条件 a 为真时需要证明 P。前置条件本身也在集合中，先前步骤失败时不会归咎于后续步骤。

## 公共写入路径

[提取器](../verification/production.py) 从编码器的返回对象反查接收同一对象的内部函数，再让 LLVM 从这个函数的全部直接使用者反向扩充映像。目标地址被间接使用、调用签名不合或结果对象的归属改变都会中止这次证书生成。原始入口的指令地址在扩充后保持不变。实际入口、参数声明、SSA 操作数和返回位置见 production.json 的 wrappers。

[Forwarding.v](../verification/Forwarding.v) 在映像上归约每个入口的准备步骤。writer_execution 对有同步执行的任意入口证明，首个直接调用接收同一个结构返回对象和逐指令求出的整组实参，或者此前的 Qt 调用已按契约抛出异常。对内部调用的返回和异常，证明继续使用的栈、堆释放和外层续点。writer_coverage 把这一结论用于同步轨迹中的每次访问，失配时仍给出首次分叉和 G 中的失败成员。

全文、完整块、所有者、插入框架、表后续写和裁剪区间共用写入循环。裁剪区间至多分开处理两个不完整的边缘。完整的内部结构由同一 BlockWriter 连续编码。保留原文一侧的前缀和围栏不重复生成。候选切片、单元格内编辑、跨结构拼接、异常原文恢复和内容比较的语义充分性仍需独立核对。入口的执行证明不自动证明调用者选对了区间，也不保证编码字符串本身满足文法。

## 原生通道

[instrument.cpp](../verification/instrument.cpp) 读取应用位码，在真实函数入口、返回和指令位置插入观测。运行库的补充位码只用于推导，不注入正常程序。编码器和解码器的实参位置由返回对象和实际调用的 SSA 使用关系决定。每次调用持有独立序号，回调和递归不会根据函数名匹配返回。

[observe.cpp](../verification/observe.cpp) 通过 Qt 公开接口读取完整文本、段落、列表、富文本片段、框架和单元格格式。记录保存在调用方持有的 Capture 中，不自动读取文件或写日志。仅在观测构建内可调用 guidance_capture_codec，参数为 GUI 线程上有效的 Editor 指针和 Capture 指针。返回 1 表示比较接受，0 表示拒绝，-1 表示观测未完成。返回值不能代替覆盖证明。

[独立回读器](../verification/erasure.cpp) 核对探针位置、参数来源与正常返回，移除探针并比较 LLVM 模块。模块结构一致无法排除运行时干扰。调用方可显式调用 guidance_capture_packet 获取带映像摘要的观测字节。其中含文档正文，须私下保存。用 python3 -B verification/packet.py 记录文件 新的私有目录 可请求 Rocq 重新编码核对、配对并判定记录。未得到完整配对和得到不一致的载荷是不同结果。两种情况都能定位观测义务，单靠记录无法判定产品故障。

当前观测器提供控制流与边界载荷，不能单独导出任意机器时刻的堆、寄存器、Qt 对象存储和回调效果。C++ 的 Capture 与 Rocq 中的 Execution 不是同一个类型。不得把缺失部分填作成功值。保留的原生程序仅用于独立审查，不能代替正常安装包。

## 核验结论及边界

- cover_all 对输入不符、实际出口缺失或与输入不符构造有限集合中的失败见证。trace_coverage 给出逐步对应或最早不匹配位置及其成员。该结论针对任意 ABI 抽象轨迹。
- abi_targets 在真实程序映像上核对生产 AST 推导出的实参序号和调用目标。source_dispatch 核对任意长度正常遍历中分支对应的内容生产者、写入者和交接的 SSA 对象。异常和不能继续归约的情形仍由动态执行义务处理。该定理没有假定每个字符串内部的语法正确。
- fixed 证明编号独立于输入、上下文和执行记录。同一编号可以有无限多个实例。
- closes 证明同一次执行中所有成员成立可推出目标等式。locate_difference 从差异返回一个带证明的编号，同时给出成员资格和该实例不成立的证明。closes 同时推出模型解码结果、独立记录读出的文档都等于输入，且提取机器有一个返回真的执行。faithful 证明重放和模型具有同样的有限返回行为。
- Qt 按用户指定的外部定理处理。调用方仍需满足由实际接口推导的参数、内存、返回和异常条件。未确认归属的间接调用不获得 Qt 契约。[独立读取](../verification/interface.cpp) 校验 Qt 调用字段，两个提取路径仍共用 LLVM。
- 覆盖定理针对提取映像、任意具可判定相等性的文档语义类型和有限事件记录。记录缺失可以暴露重放缺口，不能单独证明产品故障。尚需独立验证实际进程到入口内存及事件记录的完整映射、Qt 观测与文档语义的对应、C++ 到 LLVM 的保真性和线程干扰。不能据此宣称全部实际程序错误都已覆盖，也不能把静态阻塞数当作错误数。

在报告目录可重放核验。

~~~sh
for module in Code Memory Semantics Contracts Derivation Frontier Replay Correspondence NativeTrace Boundary Capture PacketVerdict Emission Forwarding NativeCodec Generated
do
    rocq compile -q "${module}.v" || exit 1
done
rocq check -silent -o Generated
~~~

历史位置仅在生成完成后用 skills/guidance-proof/scripts/reconcile.py 独立核对。旧清单不参与 G 的生成。
