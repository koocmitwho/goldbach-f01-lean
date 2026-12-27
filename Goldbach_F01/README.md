# 哥德巴赫主台 F01　正向证明与独立复验

[研究台题目](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-focus-short-poor-count)　`L-goldbach-focus-short-poor-count`

**已完成**　原题和加强版在 Windows 本机用 Lean 4.36.0 检查。选题时该题处于开放状态，随后他人在平台完成。本次没有认领、报备、上传或提交。

## 建议阅读顺序

| 用途 | 文件 |
|---|---|
| 核对原始命题与正向证明 | [简短版单文件](F01/lean/Conjectures/Goldbach/FocusShortPoorCount.lean) · [中文证明](F01/数学证明.md) · [核验报告](F01/核验报告.md) |
| 核对高阶矩路线对同一道题的证明 | [加强单文件](加强单文件/lean/Conjectures/Goldbach/FocusShortPoorCount.lean) · [隔离复验说明](加强单文件/核验说明.md) |
| 查看任意阶节省、连续正位移与额外结果 | [模块化证明入口](加强版/lean/GoldbachLocal/HighActual.lean) · [高阶矩推导](加强版/高阶矩证明.md) · [核验报告](加强版/核验报告.md) |
| 理解 RH、Dirichlet GRH 和算术张量几何各自的用途 | [来源与范围](来源与定理适用范围.md) · [素数对数独立性的应用](附录/素数对数/数学说明.md) |
| 核实材料 | [原题编译、公理与内核日志](F01/核验/原题编译_公理_内核重放.log) · [文件哈希清单](SHA256清单.json) |

简短版与加强单文件都叫 `Conjectures.Goldbach.FocusShortPoorCount`。**两者择一，分别编译**。一个版本不导入另一个版本。模块化加强版另有连续位移段、秩判据和逻辑边界的推导。单文件节选保留原题及高阶少表示计数的主线，省略这些旁支。

## 证明了什么

固定 \(H=\lfloor\sqrt n\rfloor\)，\(A(n,j)\) 数的是 \(3\le p\le\lfloor n/2\rfloor\) 且 \(p,n+2j-p\) 同为素数的位置。原题证明对一切充分大的偶数 \(n\) 有
\[
 \#\{1\le j<H:1000|A(n,j)|(\log n)^2<n\}\,\log n\le16H.
\]

加强版先固定 \(1/3<d<1/2\) 和自然数 \(k\)。对一切充分大的偶数 \(n\) 及全部整数 \(n^d\le W\le H\)，有
\[
 8(\log n)^k\,\#\{1\le j<W:2|A(n,j)|(\log n)^2<n\}<W.
\]
门槛提高了 500 倍，适用范围还包括较短的窗口。两份证明都没有给出使估计生效的最小数值起点。它们允许个别位移失败，因而不能仅凭这些结果宣布强哥德巴赫猜想已解决。

## 复验要点

- 每份单文件保留同一冻结声明，摘要为 `8dfb4e5171db7d8d4a930a5b6615e48db7a73baa70a73cf89d329d256ea6a183`。其中未用局部定义 S 的警告按原文保留。
- 本地使用锁定版 [goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/1b5567f69ed87a0a024d48b93b45e278238026ad) 和该版本的工具链、Mathlib、社区依赖及 GRH 源码。包内仅含证明、核验记录和说明，不含已安装的二进制工具链、外部缓存或任何登录凭据。请不要用新版依赖替换锁定的模块。
- 在原 D 盘环境，主证明可用 `D:/Goldbach/20261226/tools/Verify-F01.ps1 -Part Both` 复验。附录的显式前提归约只用于独立核对中间推导，正式入口的真实导入已另行编译并审计。
- 使用 Python 3.10 或更高版本在解压根目录运行 `python 核对交付清单.py` 可复核各文件字节和两个同文声明。该脚本不会运行 Lean。清单不包含它自己。压缩包整体 SHA-256 另见包外回执。
- [许可](LICENSE) 和各文件内署名随材料一起保留。正式的在线核验、首证归属及学术新颖性均不属于这份本地核验的结论。
