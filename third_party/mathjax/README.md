# MathJax 数据与原生公式渲染

本目录中的数据由 Guidance 原有的 MathJax 离线包转换而来，采用 [Apache License 2.0](LICENSE)。参考版本为仓库提交 `0d8803f` 的 `third_party/mathjax/mathjax_bundle.mjs`。构建和运行只读取编译进程序的静态数据，无需原始脚本。

| 文件 | 用途 |
| --- | --- |
| `texcommands.inc` | 原包 `AllPackages` 配置下的命令、环境、文本模式、命名色和否定符号映射 |
| `texdata.inc` | 数学符号、字符分类、字体变体、去重字形轮廓与度量 |
| `texstretch.inc` | 可伸缩括号、箭头和重音符号的拼接数据 |

`src/document/texinput.cpp` 按输入顺序处理宏、环境定义、标签和前向引用。文档中的公式保留原始源码，展开结果只作为渲染输入。`texparser.cpp` 负责参数和数学原子，`texextensions.cpp` 处理命令，`texenvironments.cpp` 处理行列、证明树和交换图，`texsvg.cpp` 计算几何并生成独立 SVG。内部几何单位为千分之一 em。

维护时按原包的命令映射及对应处理函数核对参数顺序、缺省值和作用域。例如 `AlignedArray` 先读取可选的垂直对齐，再交给 `Array` 读取列格式。普通命令 `\array` 使用 `Matrix` 的单参数语义。两者不能相互替代。

输出为静态图像。`\toggle` 取第一项，提示写入 SVG 标题，样式只处理支持的颜色属性。程序不执行网页事件，不加载外部脚本或 TeX 包。命令表的覆盖范围与逐像素排版一致性需要分别判断。
