# Guidance 文件格式

以下对应 `notebook.json` 的版本 `"20261221"`。遇到不同版本，先按实际版本读源码。应用源码位于 `src/` 下的 `app/`、`cli/`、`document/`、`editor/` 和 `storage/`。

## 定位与索引

`formatting.h` 的 `preferences()` 使用 Qt 用户级 INI。Windows 常见位置为 `%APPDATA%\Guidance\preferences.ini`，Linux 常见位置为 `~/.config/Guidance/preferences.ini`。以实际配置和用户指定路径为准。

| dataLocation | 数据根目录 |
| --- | --- |
| home 或默认 | 用户主目录下的 `.Guidance` |
| portable | 软件启动时的工作目录下的 `.Guidance` |
| custom | `customDataLocation` 指向的目录本身 |

`src/storage/atlas.cpp` 读写日记本和图鉴。`notebook.json` 只存有序的图鉴引用与父图鉴 ID：

```json
{"version":"20261221","atlases":[{"directory":"main/资料","parent":""}]}
```

首页是 `main/资料/README.md`，同目录 `atlas.json` 如下：

```json
{"version":"20261221","id":"f0","title":"资料","items":[
  {"id":"s0","parent":"","title":"专题","file":"专题.md","eol":"LF"},
  {"id":"s1","parent":"s0","title":"小节","file":"专题/小节.md"}
]}
```

- ID 在日记本内唯一。保留顺序、ID、`private`、`readOnly`、`eol` 和未知字段。词条由所在图鉴确定 `owner`。CLI 的 `kind` 和 `owner` 不写入 `atlas.json`。同一图鉴的词条可嵌套，父链不得成环，最多 64 层，总节点上限 100000。
- `file` 相对图鉴目录，正斜杠分隔，文件名不以点开头，忽略大小写后唯一。`README.md` 保留给首页。只发现本层普通 Markdown，子目录内仅按登记的明确路径读取，不跟随符号链接或联接。结构修改先锁索引、图鉴元数据及相关文件，复核版本后最后发布索引。
- 文本为 UTF-8，保留已有 BOM 和换行，单个索引、正文或排版文件上限 64 MiB。Qt `CacheLocation` 下的 `formulas/`、`rollback/`、`locks/` 分别保存公式缓存、活动窗口的启动快照和本机写锁。写锁文件名是规范绝对路径（正斜杠，Windows 先 casefold）的 UTF-8 SHA-256 小写十六进制加 `.lock`，索引用 `notebook.json` 的路径。不要手删活动窗口的快照或锁。

## 正文与排版

独立文档和词条各自只有一份正文。保留 BOM、原换行和已有转义，不添加版本头、完整 HTML 副本或 `.md.html`。旧文件仅在签名及内容核对成功后合并。

1. 文字样式用 `<span style="color:#c01234">文字</span>`，链接样式直接写在 `<a>` 上。段落对齐用段首 `<span data-guidance-block style="text-align:center"></span>`。图片和图注需要各自设置。
2. 图片保存到当前页面目录的 `assets/`，尺寸写成 `![图名|360x210](assets/图.png)`。公式保留 LaTeX 并默认继承字号，显式字号和颜色使用行内 CSS。表格保留 Markdown 竖线，显式布局在表前独立的 `<style>` 块中使用标准 CSS。保留未修改内容的原始写法。
3. `RichDocument` 供内存快照及旧版兼容使用。编辑或粘贴源码时不要重排未涉及的源文，不得仅凭连续星号或空格推断原意。

### 表格与任务状态

- 从 `src/editor/writingpage.h` 的 `hitsTaskMarker` 和任务按钮逻辑核对当前版本。点击命中要求真实的文本列表块和非空 marker。普通方框字符、HTML 表单控件及 CSS 伪元素不能提供相同行为。
- 任务单元格用 `- [ ]` 或 `- [x]`，保留原任务的文字和其他格式。回读检查列表块和勾选状态。
- 未进行同版本回读时明确说明文件验证范围。用户禁止 GUI 时不要为验证启动应用或窗口探针。相关行为可查 `tests/probes/list-marker-product-probe.cpp`，普通列表测试不代表表格测试。

## 本地链接与原生 ZIP

- `Ctrl+K` 可插入网址、文件链接或日记本内已保存的公开页面。默认单击打开；启用「按住 Ctrl 单击打开超链接」后用 Ctrl 加单击。文内标题用 `#标题`。同一日记本内的页面和文档在当前窗口跳转。
- `filelink.h` 的 `encodeFileLink` 默认在同一挂载点（Windows 同一盘符）使用相对路径。文件链接开关为 `relativeFileLinks`，默认开启；页面和最近记录中的已保存目标独立优先使用相对路径。跨挂载点、跨盘或关闭文件相对路径时，文件链接写成 `file:///` URI。
- `documentLink` 按当前页面目录解析。外部图鉴引用用 `{"mount":"../资料","parent":""}`，相对日记本根目录解析。首页为 `../资料/README.md`，元数据为 `../资料/atlas.json`，词条路径与本地图鉴相同。用 CLI 的 `absolutePath` 核对实际位置。
- 中文目录和文件名直接写 UTF-8 原文，不对整条路径调用 `quote()` 或 `as_uri()`。只转义会干扰解析的字符，例如文件名中的空格、`#`、`?`、`%` 分别写 `%20`、`%23`、`%3F`、`%25`，Markdown 目标中的括号可写 `%28`、`%29`。先分离查询和片段，不要转义 `#page=3` 中作为分隔符的 `#`。转换旧链接后核对解析结果与原目标一致。
- 只读脚本的 `--links` 核对常见行内 `file:///` 地址，跳过远程主机。相对路径、引用式链接、复杂转义、代码示例和特殊图片写法需要另按原文检查。含素材图片且签名无法确定时，核对 `mdstore.cpp` 的匹配规则再判断缓存是否过时。
- `entryarchive.cpp` 的原生 ZIP 根部为 `guidance.json`，包含 `format` 为 `Guidance-1`、`scope`、`roots` 和 `assets`。范围可为 `dictionary`、`first` 或 `second`，后两者只有一个根。每个节点保留 `title`、`body`、`eol`、`bom`、`private`、`children` 和 `entries`。同类子项在 children，图鉴拥有的根词条在 entries。body 包含行内样式并使用内部素材路径。旧包中单独的 rich 字段只在导入时读取。
- 仅按授权范围打包子树。收集正文、富文本及块元数据中引用的素材图片。assets 将 `assets/原名.png` 映射到小写 SHA-256，ZIP 成员是 `assets/哈希值`，同内容只写一次。无素材时为 `{}`。外部文件链接仍依赖原路径。验证清单、成员哈希、引用集合和私密范围，拒绝意外路径及链接。压缩整个词库目录不能代替原生导入包。
