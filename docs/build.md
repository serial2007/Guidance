[Guidance](../README.md) / 安装与构建

# 安装与构建

## 安装

先查看发布页的附件，选择适合系统和处理器架构的软件包。Linux 安装命令在软件包所在目录执行，目录中有多个版本时请写明文件名。

| 平台 | 安装 | 卸载 |
| --- | --- | --- |
| Windows x64 | 运行 `Guidance-Setup-x64.exe`，默认装在 `%LOCALAPPDATA%\Programs\Guidance` | 设置 → 应用 → 已安装的应用 |
| Arch Linux | `sudo pacman -U ./guidance-*.pkg.tar.zst` | `sudo pacman -R guidance` |
| Debian / Ubuntu | `sudo apt install ./guidance_*.deb` | `sudo apt remove guidance` |
| Fedora | `sudo dnf install ./guidance-*.rpm` | `sudo dnf remove guidance` |

如果从发布页下载了 Arch x86_64 包和同名 `.sha256` 文件，可先在该目录执行 `sha256sum -c guidance-*-x86_64.pkg.tar.zst.sha256` 核对下载内容。

Arch 用户也可以从当前检出的源码构建。安装 `base-devel` 后，在仓库根目录以普通用户执行以下命令。只想生成安装包时将 `-si` 改为 `-s`。

```sh
cd packaging/arch
makepkg -si
```

Windows 可用 PowerShell 的 `Get-FileHash .\Guidance-Setup-x64.exe` 核对随附的 SHA-256。安装后可在系统的「打开方式」里选择 Guidance，原有默认应用保持不变。

## 从源码构建

需要支持 C++17 的编译器、CMake 3.17+、Qt 6（最低 6.5）、ICU、MD4C、libarchive 和 zlib。Qt 组件包括 Widgets、Svg、PrintSupport、Network、Xml、Concurrent，Linux 还需 DBus。MD4C 使用默认的 UTF-8 接口。

在仓库根目录用 Ninja 构建。Linux 本机构建默认优先使用 Clang。也可以显式指定编译器或工具链。

```sh
cmake -S . -B build -G Ninja -DCMAKE_BUILD_TYPE=Release
cmake --build build --target Guidance
./build/Guidance
```

程序使用 C++ 渲染公式与高亮代码。离线词库和语法数据由构建系统复制到 `build/data/`，Linux 系统安装时位于 `/usr/share/guidance/`。可用 `GUIDANCE_LANGUAGE_DATA` 指向包含 `readings/` 和 `syntax/` 的目录。仅复制可执行文件会遗漏这些资源。

| 打包目标 | 在仓库根目录执行 |
| --- | --- |
| Arch Linux | `(cd packaging/arch && makepkg -s)`。包版本见 [PKGBUILD](../packaging/arch/PKGBUILD) 的 `epoch`、`pkgver`、`pkgrel` |
| Debian / Ubuntu | Release 构建后执行 `cpack --config build/CPackConfig.cmake -G DEB`，需 `dpkg-dev` |
| Fedora | Release 构建后执行 `cpack --config build/CPackConfig.cmake -G RPM`，需 `rpm-build` |
| Windows x64 | MSVC Release 和 Inno Setup 6.7 或更高版本，执行 `cmake --build build --config Release --target windows-installer`，安装程序和校验文件位于 `build/dist/` |

Windows 默认用 `windeployqt` 部署 Qt 和插件。若需要自行部署，可在配置阶段指定 `-DGUIDANCE_DEPLOY_WINDOWS=OFF`。依赖库应与 Qt 使用相同的架构和兼容的工具链。构建选项见 [CMakeLists.txt](../CMakeLists.txt) 和[打包规则](../cmake/Packaging.cmake)。

### 发布 Arch 安装包

启用 GitHub Actions 的自动发布工作流后，推送新的 `v<pkgver>-<pkgrel>` 数字标签会用该标签的源码和 [PKGBUILD](../packaging/arch/PKGBUILD) 构建 Arch Linux x86_64 包。版本匹配且构建、上传和校验成功后，GitHub Release 会附上 `guidance-<pkgver>-<pkgrel>-x86_64.pkg.tar.zst` 和同名 `.sha256` 文件。打包脚本在包内保留 `epoch`，标签和发布文件名省略该字段。普通分支推送不会触发发布。

### 开发资料

- [开发约定](../AGENTS.md)说明编辑、格式、渲染和视口的职责。
- [编解码覆盖核验](codec-coverage.md) 从生产构建推导往返等式的剩余义务，独立运行 `cmake --build build --target GuidanceVerify`。
- [形式化核验](../formal/README.md)说明怎样用 Clang 和 Rocq 复核编辑、原文归属和解析规则。[证明缺口清单](../formal/OPEN_OBLIGATIONS.md)按失效方式列出待核对的前提。现有证明覆盖部分性质，完整 Qt 操作序列仍有未证明的环节。
- [历史问题记录](../KNOWN_ISSUES.md)保留特定版本的观察和测量条件。回归入口为 [tests/run_tests.sh](../tests/run_tests.sh)，另需 Qt Test 和 Python 3。
