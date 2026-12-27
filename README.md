# 哥德巴赫短区间引理 F01 · Lean 4 证明

[下载完整原包](dist/Goldbach_F01_本地证明与复验.zip) · [简短证明](Goldbach_F01/F01/lean/Conjectures/Goldbach/FocusShortPoorCount.lean) · [加强证明](Goldbach_F01/加强单文件/lean/Conjectures/Goldbach/FocusShortPoorCount.lean) · [核验报告](Goldbach_F01/F01/核验报告.md)

在一个固定的短区间里，有多少个偶数的素数对表示偏少？本仓库收录了 [Goldbach 主研究台 F01](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-focus-short-poor-count) 的两份 Lean 4 证明，以及一个适用于更短区间和更高表示门槛的加强结果。

These Lean 4 proofs bound the number of shifts with few Goldbach representations in short intervals. The estimates allow exceptional shifts and do not establish the binary Goldbach conjecture.

## 两个计数界

设 $n$ 为充分大的偶数，$H=\lfloor\sqrt n\rfloor$，$L=\log n$。在 $[3,\lfloor n/2\rfloor]$ 中，取所有使 $p$ 与 $n+2j-p$ 同为素数的整数 $p$，记成集合 $A(n,j)$。首个素数的上界对所有位移保持不变。

**F01 原题**限制了达不到 $n/(1000L^2)$ 个表示的位移数。

$$
L\,\#\{1\le j<H : 1000\,|A(n,j)|L^2<n\}\le 16H.
$$

**加强结果**把表示门槛提高到 $n/(2L^2)$。先固定 $1/3<d<1/2$ 和自然数 $k$，再让 $n$ 充分大。对每个满足 $n^d\le W\le H$ 的整数 $W$，都有

$$
8L^k\,\#\{1\le j<W : 2\,|A(n,j)|L^2<n\}< W.
$$

起点可以依赖 $d$ 和 $k$。这两个不等式都允许个别位移例外，无法据此断言每个偶数都有素数对表示。

## 阅读与复核

| 内容 | 入口 |
| --- | --- |
| 从短区间误差估计推出原题 | [中文推导](Goldbach_F01/F01/数学证明.md) · [冻结声明](Goldbach_F01/F01/核验/冻结命题.txt) |
| 高阶矩与连续正位移 | [证明思路](Goldbach_F01/加强版/高阶矩证明.md) · [HighActual.lean](Goldbach_F01/加强版/lean/GoldbachLocal/HighActual.lean) · [模块化核验](Goldbach_F01/加强版/核验报告.md) |
| 单文件交叉核对 | [隔离编译和内核重放](Goldbach_F01/加强单文件/核验说明.md) · [原题日志](Goldbach_F01/F01/核验/原题编译_公理_内核重放.log) |
| 已用定理与来源 | [RH、Dirichlet GRH 和算术张量几何](Goldbach_F01/来源与定理适用范围.md) · [素数对数附录](Goldbach_F01/附录/素数对数/数学说明.md) · [代码出处](Goldbach_F01/加强版/SOURCES.md) |

两份单文件保留相同的冻结声明，模块名均为 `Conjectures.Goldbach.FocusShortPoorCount`。请在**互相隔离的环境中分别编译**。本地使用 Lean 4.36.0 和 [goldbach-proofs 锁定提交](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/1b5567f69ed87a0a024d48b93b45e278238026ad)，两版均通过编译、公理检查和指定模块的内核重放。仓库保留[依赖清单](Goldbach_F01/F01/核验/871份依赖双哈希与顺序.json)，不附带工具链或已编译依赖。

在仓库根目录用 Python 3.10 或更高版本运行以下命令，可以核对 96 个文件的摘要和两份 Lean 声明。该命令只检查文件，不执行 Lean。

```sh
python Goldbach_F01/核对交付清单.py
```

[原包 SHA-256](dist/Goldbach_F01_压缩包核验.json) 为 `e9620404788bc267e7262373d950cefc3b51d8ca11712bb342157a45001e0ae3`。原包包含 97 个文件，含清单本身。

## 归属与许可

平台的[已完成记录](Goldbach_F01/附录/原始声明/完成正文后官网详情.json)属于其他贡献者。本仓库公开的是本地完成和核验的版本，未向研究台提交。原包中关于“未上传”的记录描述的是本次 GitHub 发布前的状态。

[Apache-2.0](LICENSE) · [原包目录](Goldbach_F01/README.md)
