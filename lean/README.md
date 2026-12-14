# 数学研究稿的 Lean 4 验证工程（第 127 批）

输入：用户提供的 `maths-20261213(1).zip`，SHA-256
`48069d7ae1e50b689e2a37d6089df6470e2bc5c61c14eeb0cda434d71701b693`。原始稿件未修改。

这是**分层验证**：`BHWitness/` 的具体反例是闭合的；`Suite/` 包含新闭合的有限证书、独立定理以及主证明中已经接上的推导。第 12 批已闭合一般有限 FKS、主坐标盒查询定理与拟阵 Part I。第 21 批闭合任意长度有理 PPT 通道的非可分复合；精确单通道指数与一般最低秩仍须看具体定理及其显式前提。此前已闭合原包 6×10 PPT 态的不可分性；本次新增内容和实际编译边界见 [第127批说明](第127批说明.md)。具体边界按 [最新原稿映射](data/latest-manuscript-crosswalk.md) 和 [验证清单](覆盖与缺口.md) 查看。本文不评价论文原创性、优先权或期刊级别。

## 重验

1. 安装 [Lean/elan](https://lean-lang.org/install/manual/)，本项目固定 Lean 4.19.0 与 mathlib v4.19.0。
2. 在工程目录运行 `lake update`（如果此前没有检出依赖），随后运行 `lake exe cache get Suite.lean BHWitness.lean`。
3. 运行 `lake build`，或用 `bash verify.sh` 按依赖顺序逐个编译，内存用得更少。
4. 各文件末尾的 `#print axioms` 给出实际使用的公理。有限表走 `native_decide` 的结果会列出 `Lean.ofReduceBool`，依赖 Lean 编译器；其他列出的 `propext`、`Classical.choice`、`Quot.sound` 是标准 Lean/mathlib 基础。

本工程不调用原压缩包里的 Python 脚本来充当证明。有限数据转写或求得的逆、分解，只作为输入；相应等式与有限验证在 Lean 中重验。
