# Guidance 编解码覆盖核验

在 Linux 上安装项目的编译依赖、Python 3.11 以上、Clang、同版本 LLVM 开发工具和 Rocq Corelib。Arch Linux 可通过 `clang`、`llvm` 和 `rocq` 提供额外工具。在仓库根目录运行

```sh
cmake -S . -B build -G Ninja
cmake --build build --target GuidanceVerify
```

核验在 `build/verification` 中使用独立的 Release 构建。先看 `verification.json`。只有 `status` 为 `derived` 才能使用同一次运行生成的 `report/REPORT.md`。运行中断或输入变化时，旧报告可能仍在磁盘上。推送和 PR 的工作流也生成报告。

**通过表示覆盖推导得到内核认可。它没有证明产品不存在错误。** 只接受零剩余义务时可运行 `python3 -B verification/run.py --require-closed`。仍有开放项会返回 2。构建、提取或内核检查失败会返回非零。

## 总目标

令 \(E\) 和 \(R\) 表示同一配置下的编码和解码。对任意文档上下文和内容，要求

\[
  R(E(C[x]))=C[x].
\]

[Composition.v](../verification/Composition.v) 用任意类型的上下文函数量化 \(C\)，其中包括恒等函数。这个目标要求编码和随后解码都能正常返回，并且所有可能的返回结果相同。模型允许关系有多个结果，不能靠挑一次成功结果满足目标。

生成器在中间表示 \(w\) 处分解复合等式。若两个输入都能写成 \(w\)，读取 \(w\) 后必须同时恢复两个输入，因此它们必须相等。若 \(w\) 被读为 \(y\)，那么 \(y\) 必须也能写成 \(w\)。反过来，这两个结论与正常返回条件一起可以推出原等式。`necessary` 和 `sufficient` 分别证明两个方向。这里允许同一文档有不同的合法拼写。

这些通用推理规则只依赖复合关系。入口来自 `Markdown::write` 和 `Markdown::read`。生成器不读取旧引理前提、用户给出的例子、指定格式组合或手写业务断言。

## 从源码生成证明

1. [ir.py](../verification/ir.py) 读取 Ninja 的 Guidance 生产命令，保留预处理和目标 ABI，另行生成带行号的 LLVM 位码。捕获点在优化前。链接所有编译单元，再用 mem2reg 提升局部变量。
2. [lower.cpp](../verification/lower.cpp) 检验链接模块，保留两个入口的基本块、SSA 操作数、后继、调用和源位置。可能直接接触输出参数的写入点用于分组，不用于排除执行。
3. [SSA.v](../verification/SSA.v) 定义寄存器、并行 PHI、选择、整数相等比较和分支。其他操作按指令位置保留为参数。调用返回、异常转移、指针和对象效果都不能默认无影响。
4. [generate.py](../verification/generate.py) 从正常返回点沿控制流反向求不动点。Rocq 在实际生成的图上逐边核验闭包和索引。`all_paths` 通过归纳覆盖任意长度的有限返回路径，无需枚举上下文或设定循环次数。
5. [Locality.v](../verification/Locality.v) 证明在初始状态和观察方式固定时，清单外的原语实现变化不会改变模型的执行关系。生成的 `NativeCodec.v` 另证明实际列出的原语位置和语义程序计算出的集合相等。
6. `coverage` 将总目标与本次生成的剩余义务建立等价关系。`counterexample_location` 从失败见证导出有限集合内的具体未满足项。没有正常结果的证据与读回值不等的证据分别处理。求解超时、空日志和未建模操作均不能充当反例。

## 可信边界

`program.json` 和 `units.json` 记录入口代码与构建来源。`residuals.json` 保存未消去的复合义务。`primitives.json` 记录仍需解释的操作。`boundaries.tsv` 是两个入口的直接调用闭包中遇到的外部、间接和内建调用。它不是运行时可达性证明。

结论适用于抽取的控制流及其参数化语义。Clang、LLVM、转换器和宿主机属于工具边界。仍需建立实际 Qt 状态、文档相等性、环境初值、调用效果、回调和程序最终观察与参数的对应关系。正常返回的存在性仍是义务。没有这一层证据时，不能声称所有 C++ 故障都在语义清单内，也不能把某个归组位置说成故障根因。

可在报告目录独立重放内核检查

```sh
rocq compile -q SSA.v
rocq compile -q Composition.v
rocq compile -q Locality.v
rocq compile -q NativeCodec.v
rocq check -silent -o NativeCodec
```

旧的 [局部证明](../formal/README.md) 可单独审查。新入口不从这些声明产生义务。
