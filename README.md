# 数学研究与 Lean 验证

这里整理数学研究原稿，以及用 Lean 4 对照核验这些原稿的源码和证书。**源码可以直接在 GitHub 上看**，也可以克隆仓库或下载完整验证包。

## 研究原稿

这些是本次 Lean 核验实际对照的 **2026 年 12 月 13 日数学研究稿**。[原稿目录](papers/)包含 26 份 PDF、LaTeX 源码和相关文字补编。

| 从哪里读 | 对应问题 |
| --- | --- |
| [中文研究简报](papers/pdf/overview.pdf) | 方向概览、主要结果和稿件入口 |
| [Füredi–Kahn–Seymour 加权匹配](papers/pdf/fks.pdf) · [精确抽样](papers/pdf/fks-sampling.pdf) | 非均匀超图的匹配与有理抽样 |
| [PPT 通道复合](papers/pdf/ppt-index.pdf) · [乘积零点](papers/pdf/product-zeros.pdf) | 纠缠破坏指数与乘积零点 |
| [极端 PPT 态的最低秩](papers/pdf/three-by-n.pdf) · [一般维数秩界](papers/pdf/rank-bound.pdf) | 低秩结构、极端性与明确的达到例 |
| [拟阵交](papers/supplements/matroids_alt/exact_sparse.pdf) · [Frankl 熵补编](papers/supplements/frankl_entropy/) · [Pratt 树定量稿](papers/supplements/pratt/output/pdf/quantitative.pdf) | 另外三条验证线及原始参数 |

原稿保留原文和署名。哪些命题已有 Lean 证明、哪些只核了部分条件或段落，见下方验证表和[逐稿覆盖清单](lean/data/latest-manuscript-crosswalk.md)。

## Lean 4 形式化验证

这里公开的是 **V127** 快照，包含 **6,643 个 Lean 源文件**。它记录的是已核验的范围，不代表所有原稿都已完整形式化。

| 从哪里看 | 内容 |
| --- | --- |
| [源码目录](lean/) · [完整模块清单](lean/modules.txt) | Lean 工具链、证明、有限证书、数据和依赖顺序 |
| [PPT 多项式与 $S_{15}$](lean/Suite/PPTProductZerosAppendixActualGaloisS15.lean) | 原附录有理多项式的 Galois 群是 $S_{15}$ |
| [极端 PPT 矩阵的最小秩](lean/Suite/RankV10CDOriginalFiveAttainment.lean) | 对每个 $n\ge5$，实际局部秩为 $(5,n)$ 时最小总秩恰为 $n+3$，并给出达到例 |
| [Frankl 稿中的 K5 不等式](lean/Suite/FranklV22YZB22K5ActualAllFit.lean) | 覆盖原来的整个拟合参数区间；不等于已完成整篇稿件 |
| [FKS 自适应采样](lean/Suite/FKSSamplingAdaptiveTerminalClosed.lean) | 核验约化算法的精确抽样和算术计费 |
| [Pratt 多组续链](lean/Suite/PrattResumeQuantitativeActualMultiGroupFixedAfterLoss.lean) | 在列明的保留条件下，得到与组数无关的续链界 |
| [下载 V127 ZIP](Lean-Research-Verification-v127.zip) · [稿件覆盖与缺口](lean/data/latest-manuscript-crosswalk.md) | 离线复验，或按原稿定位定理和未闭合的部分 |

### 本地复验

安装 [elan](https://lean-lang.org/install/manual/) 后，使用仓库锁定的 Lean **4.19.0** 与 mathlib 提交 `c44e0c8`：

```bash
git clone https://github.com/hrx114514x/math.git
cd math/lean
sha256sum -c SHA256SUMS
lake exe cache get Suite.lean BHWitness.lean
bash verify.sh
```

`verify.sh` 按依赖顺序逐个核验；全量运行需要时间。源码中的 `#print axioms` 用来核对结论依赖的公理；使用 `native_decide` 的有限算术证书会列出 `Lean.ofReduceBool`。对证明边界和显式前提，以 Lean 定理本身为准。
