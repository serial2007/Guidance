# Guidance 1:2027-24 交接

> 这是历史推导记录。当前主命题、接入条件与审查范围见 [README](README.md)。

本次按要求冻结可打包版本。**统一证明尚未闭合。** 上一份全量内核记录覆盖 340 个模块，其中 100 个由 C++ 提取。这个计数不适用于本次发布源码。完整推导和假设清单见 [UNIFIED.md](UNIFIED.md)。

## 版本边界

- 在原仓库开发，起点为 `72a1a97169df6af2ac839f3a7b0619d7479813f6`。Arch 的 `pkgrel` 从 23 升至 24。保留未编辑块的原文。没有增加保存失败分支。
- 链接和图片先分离属性再解码。行内代码、公式遇到与围栏或外层语法冲突的载荷时，可用带 `:guidance-code-v1:` 或 `:guidance-tex-v1:` 前缀与尾部冒号的扩展表示。第三方阅读器可能显示转义内容。旧文档中完整同形的手写保留串需要兼容性审查。
- 正文字符高亮交给 Qt 原生布局，额外底色仅用于代码块。渲染证明止于应用发出的绘制指令。未运行测试、CTest、样例对照或界面复验。
- 本轮 CSS 改为整体编码属性、解码后校验，声明和字体列表共用引号、转义、注释和括号扫描。新增的 [HtmlFields.v](HtmlFields.v) 和 [HtmlBoundary.v](HtmlBoundary.v) 已分别在工作区经 Rocq 编译。后者在 CSS 闭合前提下识别起始标签，另有结束标签引理，尚未证明整个带样式链接的反解。
- 打包期间修正了 Qt 元对象编译器误读的正则原始字符串。等价拼写改变了源码指纹，运行中的全仓库核验在重新核对源码时停止。发布版本需要重新提取并独立核验。不得沿用旧的缓存签名或将构建成功当作证明。

## 接手顺序

1. 在干净的发布版本上重新生成源码清单。按 [复核说明](README.md) 配置构建目录后，在仓库根目录运行以下命令。仅做形式化核验，不加 `--compare`。

   ```sh
   python3 -B formal/scope.py
   python3 -B formal/check.py --audit /tmp/guidance-proof-audit
   ```

2. **先建唯一的组合入口。** 以整段编辑后的逻辑内容为输入，编码为单一原文，读取时只给原文和解析环境。解码结果必须保留载荷、样式、嵌套归属、对象次序和消费范围。证明同一原文只能解出同一规范化语义。不得预先传入正确切口、正确标签边界、已分段的载荷或两次读取相等的结论。
3. 复用 [CodeStream.complete_stream](CodeStream.v)、[AnchorGuard.round_trip](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/AnchorGuard.v)、[AnchorSeries.replace_links](AnchorSeries.v) 和 HTML 边界引理作为归纳步骤。将 `SourceMarkup.tokens`、`SourceLayers.expandLabel`、`scanTokens` 接到统一的样式和内容观察。覆盖任意混排、相邻分隔、HTML 与 Markdown 嵌套、简写标签、注音和强调。消除 `closedCss` 的调用方前提，优先核对字体名、未识别 CSS、注释及实体解码次序。
4. 将 [BlockCodec](BlockCodec.v)、[CodeField](CodeField.v) 和 [CodeIndex](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/CodeIndex.v) 接入同一文档模型。处理含 CSS 的代码字段、表格列界、列表缩进、跨段落引用以及前后文改变导致的重新分词。实际光标映射的端点仍需对应到完整原文。
5. 从 [RecoveryPublication.residual](https://github.com/serial2007/Guidance/blob/5a2deefbaac70e8d14fcfbccf64cd4907793194a/formal/RecoveryPublication.v) 和 [BodyProjection.index_at_every_callback](BodyProjection.v) 回接真实写入、落盘与重开。证明拒绝旧候选后现场编码的保真性，串联分散选区、合并历史、跨对象撤销重做和通知重入。按[当前公理](ASSUMPTIONS.md#可信边界)信任 Qt 模型和 Qt 函数。须核验 Guidance 读取了正确的对象和区间，并忠实编码本次操作。特别排查两次观察同时错位却彼此相等的情形。

最终验收看组合定理的实际前提和证明体。模块数、静态接线、测试通过及局部定界位置均不足以单独证明闭合。
