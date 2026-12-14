# 迭代欧拉函数与 Pratt 树研究补编

2026 年 12 月 13 日。以下均为独立复核前的研究候选稿。原可重放包 pratt-research.zip 保持不变。本补编前三篇是本轮新稿，其余三篇随附供追查依赖。

## 优先看迭代欧拉函数

[主文 PDF](output/pdf/iterates.pdf) · [源稿](pressure/iterates.tex)

[Erdős、Granville、Pomerance 与 Spiro 1990 年论文](https://math.dartmouth.edu/~carlp/iterate.pdf) 第 168 页的猜想 1 询问，设 $\varphi_k$ 是欧拉函数的第 $k$ 次迭代，$\Phi(n)=\prod_{k\ge0}\varphi_k(n)$，给定素数 $q$ 出现在 $\Phi(n)$ 中的概率是否在 $\log x$ 两侧从接近 1 降到接近 0。原文还提出了小素数一侧共用同一个例外集的加强版。

令 $L=\log x,\ T=\log L$，所有对数为自然对数。主文以假设 P 为输入，给出小素数一侧的加强版证明候选。对任意固定 $\epsilon>0$，几乎所有 $n\le x$ 都满足

\[
 \operatorname{lcm}(1,\ldots,\lfloor L^{1-\epsilon}\rfloor)
 \mid\varphi_{\lfloor T\rfloor}(n).
\]

这要求同一个迭代时刻同时容纳所有这些整数，包括素数幂。Carmichael 函数迭代到这一时刻也有相同结论。

设 $b(m)$ 为每个 $1\le j\le b$ 都整除 $m$ 的最大整数 $b$，$\omega$ 计不同素因子，$\gamma$ 是欧拉常数。在整数和素数两种起点模型中，候选定理给出
$\log b(\varphi_k(n))/T$、$\log(1+\omega(\varphi_k(n)))/T$ 与 $\varphi_k(n)/(e^\gamma T\varphi_{k+1}(n))$ 共同的极限曲线。全部 $k\ge1$ 的最大差依概率趋于零，曲线为

\[
 A_x(k)=
 \begin{cases}
 c(1-\log c),\quad c=k/T,&1\le k\le T,\\
 \max(0,1-\log(k/T)/T),& k>T .
 \end{cases}
\]

例如固定 $0<a<1$ 时，对几乎所有起始整数，$(L^a,2L^a]$ 内除去占比趋零的素数 $q$，其在欧拉迭代序列中首次出现于 $(c_a+o(1))T$，最后一次出现于 $L^{1-a+o(1)}$，其中 $0<c_a<1$ 且 $c_a(1-\log c_a)=a$。详见推论 6。

主文第 2 节把指定的素数同余类拆成互不相交的组，以两种固定跨距分别守住目标深度区间的上下边界。接着用典型整数或移位素数的许多不同素因子放大，才可对所有小模数在同一例外集外工作。第 4 节另给出不需 P 的确定性不等式，通过追踪重复素因子被逐个消耗，控制晚期剩余标签数。

## 树高猜想压缩到低端素数

[临界指数 PDF](output/pdf/critical.pdf) · [源稿](pressure/critical.tex)

若 $H(p)$ 是以素数 $p$ 为根的 Pratt 树最大边数，令

\[
 \lambda_*=\liminf_{h\to\infty}
 \frac{-1}{h}\log\sum_{\substack{p\le\exp(h^3)\\H(p)\ge h}}\frac1p .
\]

临界指数稿用 $\lambda$ 表示这个数。稿中不需 P 的部分说明，固定指数 $3$ 可以换成任意 $A>1$，且 $\lambda_*>0$ 当且仅当几乎所有 $p$ 有 $H(p)=O(\log\log p)$。在 P 下，$H(p)$ 的正常阶等于 $e\log\log p$ 当且仅当 $\lambda_*\ge1$，并给出了相应上尾概率的上极限。一项必要条件是所有充分大的素数都要满足 $H(p)\le(1+o(1))\log p$。稿中未证明 $\lambda_*>0$ 或 $\lambda_*\ge1$，所以没有解决完整树高猜想。

## 大素数一侧仍需更强条件

[额外假设下的扩展 PDF](output/pdf/sparse.pdf) · [源稿](pressure/sparse.tex)

在 P **另加 U** 下，扩展稿处理猜想 1 第一部分，即

\[
 \sup_{q>L^{1+\epsilon},\ q\ \mathrm{prime}}
       \Pr(q\mid\Phi(n))=o(1).
\]

这里上确界放在概率外，不能声称几乎所有 $n$ 一律没有大素因子。扩展稿还把 Carmichael 迭代的不同素因子数、同时整除阈值和 Pratt 树各层不同标签数的对数曲线延长到所有深度，得到 $\max(0,c(1-\log c))$。曲线在 $c=e$ 归零仍容许少量标签存活，不能用来断言树高正常阶。

扩展稿第 4 节不使用 U，另给出第一部分的精确归约。设 $q\preceq r$ 表示存在从 $q$ 到 $r$ 的素数链，允许 $r=q$。固定 $A>1$，定义

\[
 C_A(q)=\sum_{\substack{q\preceq r\\r\le\exp((\log q)^A)}}\frac1r,\qquad
 \kappa_A=\liminf_{q\to\infty}\frac{-\log C_A(q)}{\log q}.
\]

每个终点只计一次。$\kappa_A$ 与 $A$ 无关这一点不需 P。在 P 下，猜想 1 第一部分等价于 $\kappa_A=1$。若 $\kappa_A<1$，则对每个 $1<a<1/\kappa_A$，存在一列尺度和大于 $L^a$ 的指定素数，使它出现在 $\Phi(n)$ 中的概率趋于 1。判定这一局部指数仍是未解步骤。

## 假设和依赖

- P 是模素数、余数 1 的指定平均分布估计，精确量词见任一新稿首页。临界指数稿第 2 节从 [Hughes 2026 年 12 月 9 日预印本定理 12](https://arxiv.org/abs/2612.15815v1) 的素数部分推导 P。我们把该预印本明确列为条件输入。通常的 Elliott–Halberstam 猜想也蕴含 P。
- U 是对约 $\log Q/\log\log Q$ 个嵌套线性式同时为素数的上界，等于临界指数稿中的 $U_1$。它是本轮另列的未证假设。主文不使用 U，Hughes 的上述输入也没有在稿中推出 U。
- [短链主稿](output/pdf/pratt.pdf) 提供高矩筛、变维筛、路径权重和几乎处处树高上界。[多尺度稿](output/pdf/quantitative.pdf) 与 [截断稿](pressure/support/near_full.pdf) 随附作背景。它们与三篇新稿均未经独立同行评议。对照文献包括 [Ford、Konyagin、Luca](https://arxiv.org/abs/0904.0473) 及 [Bansemer、Breyer 第 8 节](https://doi.org/10.5281/zenodo.24986379)。
- 这里没有声称穷尽所有并行研究的优先权，也没有向外提交。研究价值主要取决于等长传播能否通过专家审查以及近期移位素数输入的最终状态。

## 本地复现

解压后在根目录运行 python3 src/check_critical.py 核对逐文件 SHA-256。已有 PDF 可直接阅读。安装 Tectonic 后可运行 python3 src/build_new.py 重新编译三篇新稿，结果写到 build 目录，不覆盖随包 PDF。编译通过和完整性校验均不能验证数学命题。
