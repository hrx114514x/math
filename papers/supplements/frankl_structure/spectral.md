# Exact marginal transfers for two overlapping observations

The general transfer principle controls entropy density. For the two-observation problem below, periodic configurations also give an exact limiting statement for **uniform** measures. No entropy-stability hypothesis is required.

Let \(F\subseteq 2^{[n]}\) be finite, union-closed and have a nonempty member. Let \(f,g\) be any two join-homomorphisms to finite semilattices. Use just their actual image alphabets as the left and right sides of a bipartite multigraph. Each \(x\in F\) gives one edge between \(f(x)\) and \(g(x)\). Write
\[
 A_{rs}=\#\{x\in F:f(x)=r,\ g(x)=s\}.
\]
Fix a connected component \(C\) of the graph, with alphabet block \(A_C\) and edge set \(F_C\). Suppose \(F_C\) contains a nonempty set. Write \(\sigma>0\) for the largest singular value of \(A_C\) and \(u,v\) for positive unit left and right singular vectors. Define the law
\[
 P_C(x)=u_{f(x)}v_{g(x)}/\sigma,\qquad x\in F_C.
\]
For each \(i\), let \(A_{C,i}\) be the subcount matrix restricted to edges carrying bit \(i\).

**Theorem.** There is a sequence of finite union-closed families whose uniform marginals, for *all* copies of each bit \(i\), converge to
\[
 p_i=P_C(i\in x)=\frac{u^\top A_{C,i}v}{\sigma}.
\]
In particular, if all these finitely many strict inequalities \(u^\top A_{C,i}v<\sigma/2\) hold, a finite counterexample to Frankl's conjecture follows. Conversely every finite counterexample gives such data by taking both maps constant.

**Proof.** The edge set of each component is itself closed under union. Given \(x,y\in F_C\), take a path of edges \(z_0=x,z_1,\ldots,z_k=y\) with each consecutive pair sharing an endpoint. Then \(x\cup z_0,\ldots,x\cup z_k\) is a path by the homomorphism property, starting at \(x\) and ending at \(x\cup y\).

Use \(2m\) sites labelled by \(x_1,\ldots,x_{2m}\in F_C\). Require
\[
g(x_{2k-1})=g(x_{2k}),\qquad f(x_{2k})=f(x_{2k+1}),
\qquad x_{2m+1}=x_1 .
\]
These conditions preserve union. The resulting family contains all constant words, so it is nontrivial. Write \(D=A_CA_C^\top\). Counting closed walks gives
\[
 |G_m|=\operatorname{tr}(D^m),\qquad
 \Pr_{\mathrm{unif}(G_m)}(i\in x_1)
 =\frac{\operatorname{tr}(A_{C,i}A_C^\top D^{m-1})}{\operatorname{tr}(D^m)} .
\]
Rotation by two positions and reflection exchanging positions one and two act transitively on the sites. Thus the formula holds for every site. Connectivity of the bipartite graph makes \(D\) irreducible with positive diagonal. The spectral theorem and Perron–Frobenius give \(\sigma^{-2k}D^k\to uu^\top\), which gives the claimed limit. The convergence is geometric unless it is already exact.

## Entropy interpretation

This limiting law is precisely the unique maximizer on \(F_C\) of
\[
 \Psi(P)=H(X)-\tfrac12H(f(X))-\tfrac12H(g(X)).
\]
Indeed, with \(a_r=\sqrt{\Pr(f(X)=r)}\) and \(b_s=\sqrt{\Pr(g(X)=s)}\), the log-sum inequality gives
\[
 \Psi(P)\le \log(a^\top A_C b)\le\log\sigma.
\]
Equality needs \(a=u,b=v\) and \(P(x)\) proportional to \(a_{f(x)}b_{g(x)}\). The displayed law realizes these marginals by \(A_Cv=\sigma u\) and \(A_C^\top u=\sigma v\). This proves uniqueness even if some labels in the initial trial law were absent.

If the full graph has multiple top singular components, a mixture of their maximizing laws need not coincide with the uniform finite-cycle limit. The assertion here is for each connected component. In particular, the usual universal Frankl lower bounds for uniform measures transfer *without a loss in the constant* to each such spectral law by passage to the limit. Strict inequalities in a finite lower bound may become weak in the limit.

## Use with exact arithmetic

A finite candidate can be certified without floating-point eigenvectors. Compute the two trace expressions in integers. The strict inequalities
\[
 2\operatorname{tr}(A_{C,i} A_C^\top D^{m-1})<\operatorname{tr}(D^m)
\]
for all \(i\) would already give a counterexample on \(2mn\) labelled coordinates, without generating the much larger set of all closed walks. No such counterexample is claimed here.
