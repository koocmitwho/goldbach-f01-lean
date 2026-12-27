# 参考代码及改写范围

交付目录顶层 LICENSE 是项目的 Apache-2.0 许可证。下列文件来自 goldbach-proofs 锁定版本 1b5567f69ed87a0a024d48b93b45e278238026ad。

| 已核对文件 | SHA-256 |
|---|---|
| [AtgShortLossLogSaving](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1b5567f69ed87a0a024d48b93b45e278238026ad/lean/Conjectures/Goldbach/AtgShortLossLogSaving.lean) | 4348972eae6f7acd36f3708736da632a77814c90832e5f0adbae5c464d3f2c73 |
| [AtgMovingMinorVariance](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1b5567f69ed87a0a024d48b93b45e278238026ad/lean/Conjectures/Goldbach/AtgMovingMinorVariance.lean) | b31d7c76fe8e5d5fe69c6f985950858b89f0f12db2f10556eebc423de6357174 |
| [KcOmegaVeryShortAsymptotic.ShortParseval](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1b5567f69ed87a0a024d48b93b45e278238026ad/lean/Conjectures/Goldbach/KcOmegaVeryShortAsymptotic/ShortParseval.lean) | 98a9e7a4ebec8509f861f64d0d1da516a089500ec861ea2adbba5d471d8e524d |
| [AtgQuarterWeightedTransfer](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1b5567f69ed87a0a024d48b93b45e278238026ad/lean/Conjectures/Goldbach/AtgQuarterWeightedTransfer.lean) | 66ff1da9f2dfdf43a3869ea14cd64cfc477a20e1804944eb6cf10b8eb40aa34b |
| [RedWeightedMultiplicity](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1b5567f69ed87a0a024d48b93b45e278238026ad/lean/Conjectures/Goldbach/RedWeightedMultiplicity.lean) | 23f52b7b25a495727a0f6f459e544d02f3670a8bd2e8ef06c5b08e60cdad3531 |
| [PerelliPintz1993WeightedGoldbachShortIntervalL2](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1b5567f69ed87a0a024d48b93b45e278238026ad/lean/Conjectures/Goldbach/PerelliPintz1993WeightedGoldbachShortIntervalL2.lean) | 1e875456ca750fb21dddf91b1319e8727e6d21ccb1953b5e74a23681324db708 |
| [PerelliPintz1993ShortIntervalMinorArcL2](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1b5567f69ed87a0a024d48b93b45e278238026ad/lean/Conjectures/Goldbach/PerelliPintz1993ShortIntervalMinorArcL2.lean) | ab10156f50f408f9454c789a05f54ca91aba3aef2cb9c09ad6237be31df22c1b |
| [DeepThreeQuartersFromFareyError](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1b5567f69ed87a0a024d48b93b45e278238026ad/lean/Conjectures/Goldbach/DeepThreeQuartersFromFareyError.lean) | 7eb0bc74a1cd6525db137f3fc77a7f5bb02500949422ee63bc659451c29efb7f |
| [DivisorCountSubpower](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/1b5567f69ed87a0a024d48b93b45e278238026ad/lean/Conjectures/Goldbach/DivisorCountSubpower.lean) | 5c3faec5cd216c25b21cf522b8243be0e11dbef27ce08ed57c8a51cd5a7813fd |

短窗 Parseval 的改写保留第二因子的实际支撑。极点积分从固定分母阈值推广为实数参数和逐分母弧宽。四分之一弧的展开保留对数权总量。新增的有限张量幂比较、截断约数矩、分片覆盖和大值计数再用于固定左半区间。具体署名见各文件头。

加强版最终入口为 [HighActual.lean](lean/GoldbachLocal/HighActual.lean)。它的传递导入包括 27 个本地模块和 870 个研究项目模块。其依赖不包含 F01 的原题解答或 AtgShortLossLogSaving 最终定理，但复用原论文路线的局部估计及部分证明代码。其余 3 个本地模块负责自适应二阶变化和逻辑边界检验。

为避免命名冲突，附录的 FocusFromPublished 与正式 F01 在不同环境中检查，不在同一个导入文件中混用。
