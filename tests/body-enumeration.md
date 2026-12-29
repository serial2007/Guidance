# 正文编辑与渲染枚举

先按仓库测试说明构建 GuidanceProbes，并把 Qt 和依赖库加入 PATH。Windows 在仓库根目录运行以下 PowerShell 命令，其他构建目录可指定 --exe。每例在独立进程、临时笔记本和 offscreen 平台中运行。仅使用可信测试文本。日志和失败输出含原文。

```powershell
python tests/enumerate_body.py --catalog
python tests/enumerate_body.py --fixtures --depth 1 --log commands.jsonl
python tests/enumerate_body.py --text-file sample.md --depth 1 --log sample.jsonl
python tests/enumerate_body.py --alphabet 中A --max-text 1 --ops '["h0","h1","reflow","enter","backspace"]' --depth 2
python tests/enumerate_body.py --unicode --vary-input --limit 100 --checkpoint progress.json --log cases.jsonl
```

- 有界模式逐一运行所有文本和操作序列的笛卡尔积，含空串、空操作和重复操作。上面的中A示例共 (1+2) × (1+5+25) = 93 例。固定原文可用 --text 或 --text-file。
- --fixtures 根据首个命令准备正文、选区、表格、代码块、剪贴板或历史。后续命令沿用实际编辑状态。日志包含准备步骤，编号和深度只计算枚举的操作。--fixtures 与指定原文或字符集互斥。
- 查找、替换使用当前正文的首个字母或数字。源码命令切换到源码再返回正文。公式提交 x^2，图片使用临时目录生成的 PNG，链接指向 example.invalid。只处理当前命令的预期弹窗。重新加载、视图切换、缩放和重排时核对图片、公式、行内或行外类型、公式原文及所在单元格。
- 不限长度时，文本和操作各按长度、字典序编号，两个无限维度沿对角线配对。--unicode 包含所有 Unicode 标量值，跳过代理码位。--vary-input 还将每个 text、paste、preedit、commit 的参数和 select 的两个 UTF-16 位置分别配对编码。每一步解码严格减小编号，每种有限组合都有有限编号。参数模式不支持 --depth。实际运行受时间、内存和 Qt 文档长度限制。
- 重复最后一条命令继续下一批。用相同文本、操作和边界参数，去掉 --checkpoint，指定 --start 编号 --limit 1 重放。改变程序版本后建议新建断点。日期、时间、异步排版等结果取决于运行环境。--prefix '["select:1:1"]' 可预先定位，前置操作不计入深度。
- 清单来自编辑、格式、插入、表格、代码块和正文视图菜单，另含键盘、鼠标、输入法、重排和 Markdown 重载。h0 到 h6 表示正文和标题。可指定 text:文字、paste:文字、preedit:拼音、commit:汉字、select:起点:终点。manual 列出未接入的菜单项。工具栏、文件管理等不在范围内。清单不保证包含所有上下文菜单、手势和对话框操作。
- completed 表示已派发且通用检查通过，命令有可能在当前上下文无效果。检查包括光标有效性、视口绘制、段落级别、相对字号残留及重排时文字不变。字号精度、容器、公式等由专项探针核验。未逐像素验证视觉结果。禁用、无历史、非法选区、未处理的弹窗记 skipped。异常退出、超时或断言失败记 failed 并返回非零退出码。
