# F01 加强界的复核说明

[主研究台题目](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-focus-short-poor-count) · [加强版单文件](https://github.com/koocmitwho/goldbach-f01-lean/blob/e17fd4456da0d64a3bb055c6006b29ba900d174f/Goldbach_F01/加强单文件/lean/Conjectures/Goldbach/FocusShortPoorCount.lean) · [高阶矩推导](https://github.com/koocmitwho/goldbach-f01-lean/blob/e17fd4456da0d64a3bb055c6006b29ba900d174f/Goldbach_F01/加强版/高阶矩证明.md)

这里说明如何从加强版的 `all_fixed_windows` 逐步复核原题。所有源码行号均指向提交 `e17fd44`，两份同名 Lean 入口分开编译。平台已经收录了其他贡献者的解答。以下材料供交流和独立复核，未获平台正式验收。

## 先核对量词和端点

令 $L=\log n$，$H=\lfloor\sqrt n\rfloor$。固定 $1/3<d<1/2$ 和自然数 $k$。对充分大的偶数 $n$ 以及全体满足 $n^d\le W\le H$ 的整数 $W$，定义

$$
A(n,j)=\{p\in[3,\lfloor n/2\rfloor]:p\text{ and }n+2j-p\text{ are prime}\},
\quad
B(n,W)=\{1\le j<W:2|A(n,j)|L^2<n\}.
$$

[统一窗口定理](https://github.com/koocmitwho/goldbach-f01-lean/blob/e17fd4456da0d64a3bb055c6006b29ba900d174f/Goldbach_F01/加强单文件/lean/Conjectures/Goldbach/FocusShortPoorCount.lean#L2692-L2696)给出 $8|B(n,W)|L^k<W$。充分大的起点允许依赖 $d,k$，但对上述 $W$ 一致。不能固定一个 $n$ 后让 $k$ 任意增大。

## 从积分例外到表示数例外

1. [积分例外集](https://github.com/koocmitwho/goldbach-f01-lean/blob/e17fd4456da0d64a3bb055c6006b29ba900d174f/Goldbach_F01/加强单文件/lean/Conjectures/Goldbach/FocusShortPoorCount.lean#L1923-L1924)使用 $0\le j<W$，筛出满足 $128|D(n+2j)|\ge n+2j$ 的位置。这里 $D$ 是余项截弧积分。与之相比，[表示数例外集](https://github.com/koocmitwho/goldbach-f01-lean/blob/e17fd4456da0d64a3bb055c6006b29ba900d174f/Goldbach_F01/加强单文件/lean/Conjectures/Goldbach/FocusShortPoorCount.lean#L2554-L2561)从 $j=1$ 开始。上界证明只需要后者包含于前者。
2. 令 $m=n+2j$，以 $R(m)$ 表示和为 $m$ 且两项均至少为 3 的有序素数对的个数。反射 $p\mapsto m-p$ 时，中点从 $\lfloor n/2\rfloor$ 移到 $\lfloor m/2\rfloor$，至多增加 $j$ 个位置。因此 [fold_ordered](https://github.com/koocmitwho/goldbach-f01-lean/blob/e17fd4456da0d64a3bb055c6006b29ba900d174f/Goldbach_F01/加强单文件/lean/Conjectures/Goldbach/FocusShortPoorCount.lean#L2563-L2589) 得到 $R(m)\le 2(|A(n,j)|+j)$。[half_room 和 fixed_inclusion](https://github.com/koocmitwho/goldbach-f01-lean/blob/e17fd4456da0d64a3bb055c6006b29ba900d174f/Goldbach_F01/加强单文件/lean/Conjectures/Goldbach/FocusShortPoorCount.lean#L2591-L2643) 用 $1000HL^2\le n$ 和 $\log m\le 1.01L$ 吸收端点损失，保持 $A(n,j)$ 上端不动。
3. [exception_count](https://github.com/koocmitwho/goldbach-f01-lean/blob/e17fd4456da0d64a3bb055c6006b29ba900d174f/Goldbach_F01/加强单文件/lean/Conjectures/Goldbach/FocusShortPoorCount.lean#L2669-L2688) 对固定整数 $r\ge2$ 给出积分例外数至多 $34W/L^r$。在 [from_count_rule](https://github.com/koocmitwho/goldbach-f01-lean/blob/e17fd4456da0d64a3bb055c6006b29ba900d174f/Goldbach_F01/加强单文件/lean/Conjectures/Goldbach/FocusShortPoorCount.lean#L2517-L2531) 取 $r=k+2$。因 $L\ge20$ 时 $8\cdot 34=272<L^2$，乘以 $8L^k$ 后得到严格小于 $W$ 的界。这里用到的素数分布输入包括 Dirichlet GRH 的形式化结论，详见[依赖来源](https://github.com/koocmitwho/goldbach-f01-lean/blob/e17fd4456da0d64a3bb055c6006b29ba900d174f/Goldbach_F01/来源与定理适用范围.md)。

## 回到冻结的 F01

在 [stronger_F01](https://github.com/koocmitwho/goldbach-f01-lean/blob/e17fd4456da0d64a3bb055c6006b29ba900d174f/Goldbach_F01/加强单文件/lean/Conjectures/Goldbach/FocusShortPoorCount.lean#L2698-L2706) 取 $d=5/12$ 和 $W=H$。记原题不丰富的位移集为 $P$。因为 $1000|A(n,j)|L^2<n$ 蕴含 $2|A(n,j)|L^2<n$，故 $P\subseteq B(n,H)$。令 $k=1$，可得

$$
|P|L\le |B(n,H)|L<H/8\le16H.
$$

[最后的集合比较与原题声明](https://github.com/koocmitwho/goldbach-f01-lean/blob/e17fd4456da0d64a3bb055c6006b29ba900d174f/Goldbach_F01/加强单文件/lean/Conjectures/Goldbach/FocusShortPoorCount.lean#L2708-L2742)保留了原题的常数和半开区间。结论允许个别位移例外，不能推出每个偶数都有素数对表示。

## 复核材料

- [七项公理检查及冻结类型](https://github.com/koocmitwho/goldbach-f01-lean/blob/e17fd4456da0d64a3bb055c6006b29ba900d174f/Goldbach_F01/加强单文件/核验/独立公理检查.lean.txt) · [检查输出](https://github.com/koocmitwho/goldbach-f01-lean/blob/e17fd4456da0d64a3bb055c6006b29ba900d174f/Goldbach_F01/加强单文件/核验/单文件公理和原题类型检查.log) · [指定模块内核重放](https://github.com/koocmitwho/goldbach-f01-lean/blob/e17fd4456da0d64a3bb055c6006b29ba900d174f/Goldbach_F01/加强单文件/核验/隔离单文件内核重放.log)
- 在项目根目录运行 `python Goldbach_F01/核对交付清单.py` 复核文件摘要和冻结声明。要重放证明，请先核对[隔离环境和锁定依赖](https://github.com/koocmitwho/goldbach-f01-lean/blob/e17fd4456da0d64a3bb055c6006b29ba900d174f/Goldbach_F01/加强单文件/核验说明.md)。文件摘要检查本身不执行 Lean。
- [连续正位移段](https://github.com/koocmitwho/goldbach-f01-lean/blob/e17fd4456da0d64a3bb055c6006b29ba900d174f/Goldbach_F01/加强版/lean/GoldbachLocal/HighActual.lean#L42-L47)在模块化版本中另行证明。加强单文件只保留计数主线。
