# 数学研究与 Lean 验证

这里整理两类成果：数学建模论文，以及用 Lean 4 核验数学研究稿的源码和证书。**源码可以直接在 GitHub 上看**，也可以克隆仓库或下载完整验证包。

## 1997 MCM B：怎么让 29 名董事更充分地交流？

**[A Well-Mixed Day: Designing and Repairing a Board Meeting](A_Well_Mixed_Day_Public.pdf)** 研究七轮讨论的分组和临时缺席后的排程修复。好的安排既让更多人相遇，也不让少数人总碰到同一批人。

- 推荐的 **方案 A** 覆盖了 406 对里的 391 对，每个人至少遇到 26 位同事，同一对最多同桌三次。它的平方相遇成本为 820。
- **方案 E** 覆盖了全部 180 对内部董事与外部董事的组合，并保留每人至少遇到 26 位同事的保证。
- 论文把可行安排和最优性分开：在只最小化平方成本的版本里，是否能做到 816 或 818，仍未断定。

## Lean 4 形式化验证

这里公开的是 **V127** 快照，包含 **6,643 个 Lean 源文件**。它与上面的建模论文是两项不同的工作；验证包不代表建模论文已经全部形式化。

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
