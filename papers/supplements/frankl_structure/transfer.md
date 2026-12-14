# A variational transfer principle for the union-closed sets problem

Working note, 13 December 2026. The statement below is a reduction and a collection of related theorems. It does not establish the half-frequency conjecture. All logarithms are natural.

## 1. Motivation and precise statement

For a nonempty finite union-closed family \(F\subseteq 2^{[n]}\), let \(X\sim P\) be any law on \(F\). We write \(p_i=P(i\in X)\). Choose finitely many maps \(f_j:F\to S_j\) into finite join-semilattices, with
\[
f_j(x\cup y)=f_j(x)\vee f_j(y).
\]
For instance we can use arbitrary restrictions of a set to a block of coordinates, tests of whether it hits a fixed set, or collections of these. Fix positive integers \(d_j\), put \(a_j=1-1/d_j\), and define
\[
\Phi(P)=H(X)-\sum_j a_jH(f_j(X)),\qquad
B=\max_{Q\in\mathcal P(F)}\Phi(Q).
\]
In particular \(B\ge0\) by considering a point mass.

**Transfer theorem.** For every such \(F,(f_j,d_j),P\) and every \(\varepsilon>0\), for arbitrarily large \(N\) there is a union-closed family \(G\subseteq F^N\), regarded as a family on \([N]\times[n]\), and a law \(Y\) supported on \(G\), with
\[
\frac1N\log |G|\le B+\varepsilon,\qquad
\frac1N H(Y)\ge\Phi(P)-\varepsilon,\qquad
\max_{v\le N}\|\mathcal L(Y_v)-P\|_{\rm TV}\le\varepsilon .
\]
Thus every single site's entire distribution is controlled, including each Boolean marginal. No uniqueness of the variational maximizer is assumed. The law of \(Y\) need not be uniform.

This is useful because an ordinary entropy inequality, even one proved using elaborate couplings, transfers automatically to a weighted entropy optimization with overlapping, non-singleton observations.

## 2. Proof

### Counting by a single type

For each \(j\) independently choose a uniformly random partition of \([N]\) into parts of size \(d_j\). Take \(N\) divisible by every \(d_j\). For a realization \(M\), define \(G_M\) by imposing equality of \(f_j(x_v)\) on every part of partition \(j\). These equality conditions are preserved under coordinatewise union. Constant configurations are allowed, so \(Z_M=|G_M|\ge1\).

Take a law \(R\) on \(F^b\) with rational probabilities. A list of \(b\) configurations has type \(R\) if the empirical distribution of its \(N\) rows of length \(b\) is \(R\). Write \(R_j\) for the componentwise \(f_j\)-image. Denote by \(T_R(M)\) the number of ordered lists of this type in \(G_M^b\). If all relevant counts are integral, then
\[
\mathbb E T_R
 = {N\choose NR}\prod_j
 \frac{ {N/d_j\choose (N/d_j)R_j} }{ {N\choose NR_j} } .
\]
Here the notation is multinomial. For each fixed list, randomly permuting sites makes the labels of the given type uniformly ordered. Orders that are constant on consecutive groups of size \(d_j\) are in bijection with the numerator's shorter lists. This gives the formula, with value zero if the required divisibilities fail. For all large multiples of one fixed integer they hold for the chosen rational type.

Set
\[
\Phi_b(R)=H(R)-\sum_j a_j H(R_j).
\]
For fixed alphabets and fixed \(b\), multinomial estimates give
\[
\log\mathbb E T_R=N\Phi_b(R)+O(\log(N+1))
\]
when feasible. The upper bound is uniform over changing types with these fixed alphabets.

### A mixed moment prevents large solution spaces from dominating

For any joint law \(W=(U,V)\) on \(F^b\times F\) with \(U\sim R\), the chain rule and conditioning give
\[
\begin{aligned}
\Phi_{b+1}(W)-\Phi_b(R)
 &=H(V\mid U)-\sum_j a_j H(f_j(V)\mid f_j^{\times b}(U))\\
 &\le H(V\mid U)-\sum_j a_j H(f_j(V)\mid U)\\
 &=\mathbb E_{u}\Phi(\mathcal L(V\mid U=u))\le B.
\end{aligned}
\]
Indeed every \(a_j\) is nonnegative. Counting lists with one additional unrestricted column and summing over polynomially many possible joint types now proves
\[
\mathbb E[T_R Z]\le \exp\{N(\Phi_b(R)+B)+O(\log(N+1))\}.
\]
On the event \(Z>\exp(N(B+\eta))\), the expected contribution to \(T_R\) is therefore at most \(\exp\{N(\Phi_b(R)-\eta)+O(\log(N+1))\}\). For every fixed \(\eta>0\) and sufficiently large admissible \(N\), at least half the expectation remains on the complementary event. Some realization there satisfies
\[
\frac1N\log Z\le B+\eta,\qquad
\frac1N\log T_R\ge\Phi_b(R)-\eta .
\]
The mixed moment accommodates arbitrary target laws \(P\) even when \(\Phi(P)\ll B\).

### Balancing every site and transferring the entropy

Draw \(b\) independent variables from \(P\). Condition their empirical distribution on being within total variation \(\varepsilon\) of \(P\), an event whose probability tends to one by the law of large numbers. The conditioned law on \(F^b\) is within \(o(1)\) in total variation of \(P^{\otimes b}\). The same holds after each componentwise observation. For distributions on an alphabet of size \(K^b\) at total variation distance \(\delta\), a maximal coupling gives an entropy difference at most \(h(\delta)+\delta b\log K\). Thus the functional changes by \(o(b)\). Fix \(b\) sufficiently large and approximate the conditioned law by a rational law \(R\) on the same support so that
\[
\Phi_b(R)\ge b(\Phi(P)-\varepsilon/2).
\]
Choose \(\eta\le\varepsilon/2\) in the previous step. For the resulting realization take an ordered list \((Y^1,\ldots,Y^b)\) uniformly among the \(T_R\) lists of this type. Let \(J\) be independent uniform on \([b]\) and take \(Y=Y^J\). Every row in every list is balanced by the support requirement. Consequently each site of \(Y\) has law within \(\varepsilon\) of \(P\), by convexity of total variation. Finally
\[
H(Y)\ge H(Y\mid J)=\frac1b\sum_{k=1}^b H(Y^k)
\ge \frac1b\log T_R.
\]
This proves all three conclusions.

## 3. Exact variational equivalence

For \(0<c<1\), put
\[
R(c)=\sup_{F,P:\ |F|>1,\ \max_i p_i<c}\frac{H(P)}{\log|F|},
\]
over finite union-closed families and arbitrary laws on them. The transfer theorem gives
\[
\boxed{R(c)=\sup_{F,(f_j,d_j),P:\ B>0,\ \max_i p_i<c}\frac{\Phi(P)}{B}.}
\]
The easy direction takes the empty observation list. Conversely, if \(\Phi(P)>0\) choose \(\varepsilon\) smaller than the marginal slack and apply the theorem, then let \(\varepsilon\downarrow0\). If \(\Phi(P)\le0\) the inequality is automatic. The strict cap in this definition avoids any issue with marginals exactly on the boundary.

For example, by [Sawin's Theorem 2](https://arxiv.org/abs/2211.11504), if \(p=\max_i p_i\in(0,(3-\sqrt 5)/2)\), then
\[
B\ge \frac{h(2p-p^2)}{h(p)}\Phi(P).
\]
Indeed apply the ordinary inequality to \(Y\) and an independent copy, bound the entropy of their union by \(\log |G|\), and let \(\varepsilon\) tend to zero. This conclusion uses arbitrary overlapping observations, with no independence or injectivity assumptions on them.

**The obstruction at one half.** It would suffice to prove \(R(c)<1\) for each \(c<1/2\). Taking the uniform law on a counterexample would then be impossible. Conversely, an optimizer with all marginals below \(c\) and \(B>0\) would give \(R(c)=1\). The theorem only produces laws of entropy deficit \(o(N)\) in that case. It does not assert that uniform choice from \(G\) has the target marginals. Replacing an entropy deficit per site by closeness in total variation on the entire product space would be unjustified.

## 4. Relation to earlier work

The direct counting step is in the tradition of [Vontobel's graph-cover formula for Bethe entropy](https://arxiv.org/abs/1012.0065). [Gilmer](https://arxiv.org/abs/2211.09055) and [Sawin](https://arxiv.org/abs/2211.11504) supply the entropy context. The target-law mixed moment and the balancing of all rows are the two steps employed here to pass from counting to simultaneous marginal control. No priority claim is made for these arguments.
