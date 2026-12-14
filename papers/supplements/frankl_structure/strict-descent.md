# A strict descent theorem below one half for the union-closed frequency problem

Research note, 13 December 2026. This is a conditional structural result. It excludes finite attainment of a hypothetical optimum below one half. It does not exclude a nonattained infimum.

Given a nonempty finite union-closed family \(F\) with nonempty union, write \(p(F)\) for its largest element frequency under uniform counting, and \(c_*=\inf_F p(F)\).

**Theorem.** If \(p(F)<1/2\), there exists a nontrivial finite union-closed family \(G\) with \(p(G)<p(F)\).

In particular Frankl's conjecture is equivalent to attainment of the infimum \(c_*\) by some finite family. Indeed, any full power set on at least one point has maximum frequency \(1/2\).

## 1. A realization lemma

A finite union-closed support \(D\) may itself consist of arrays of sets. Suppose \(f,g\) are two join-homomorphisms, and the bipartite graph with one edge \(f(x)g(x)\) for each \(x\in D\) is connected. Let \(P\) be a positive probability law on \(D\), with observed laws \(P_f,P_g\). If
\[
 W(x)=\frac{P(x)}{\sqrt{P_f(f(x))P_g(g(x))}}
\tag{1}
\]
is nondecreasing in the inclusion order of \(D\), then there are finite union-closed families consisting of arrays of \(D\)-words such that every site's marginal under uniform counting is arbitrarily close to \(P\).

Here are the two steps of the argument, supplied in more detail in [the spectral perturbation note](tilted-spectral.md).

* Join \(2m\) copies on a cycle, imposing equality of \(g\) on pairs \(1,2;\ 3,4;\ldots\) and equality of \(f\) on the intervening pairs \(2,3;\ 4,5;\ldots;\ 2m,1\). Weight the resulting union-closed support by the product of the \(W\)'s. All sites are equivalent under cycle symmetries. For the weighted adjacency matrix \(A_{ab}=\sum_{f(x)=a,\,g(x)=b}W(x)\), the positive unit vectors \(u=\sqrt{P_f}\) and \(v=\sqrt{P_g}\) satisfy \(Av=u,\ A^\top u=v\). Thus \((AA^\top)^m\to uu^\top\) by connectedness and positive diagonal on the left image. Counting weighted closed walks shows that the marginal at an edge labelled \(x\) tends to \(W(x)u_{f(x)}v_{g(x)}=P(x)\).
* An increasing law on any finite union-closed support can be approximated at every site by ordinary counting. Approximate the masses by positive rational increasing masses \(\nu\). In a power of the support take the upward closure of its exact type class \(\nu\). All its words have product mass at least \(\exp(-nH(\nu))\) and the type class itself has cardinality \(\exp(nH(\nu)-O(\log n))\). Uniform counting is therefore dominated by a polynomial times the product law. Exponential concentration of empirical probabilities and permutation symmetry prove the assertion. This step is the increasing-weight argument in [Peng, Section 9](https://hexagonmath.org/2612.00255v1), following a question of Gowers.

Consequently it suffices to produce \(D,f,g,P\) as in (1) with all the ordinary bit frequencies of \(P\) strictly below the target. The auxiliary observations need not be included in the ground set.

## 2. Two pools and an occasional extra observation

One may adjoin the empty set if missing, which strictly lowers all positive frequencies, and merge identical incidence columns. Hence assume \(F\) contains the empty set, has no unused or duplicate columns, and has the uniform law \(\pi\). Let \(p=p(F)<1/2\), and write \(z\) for a column of frequency \(p\). There is at least one other column, since the unique nontrivial single-column family containing the empty set has frequency \(1/2\). Index the other columns by \(i=1,\dots,k\). Put \(X_i(x)=1_{i\in x}\) and also use \(z(x)\in\{0,1\}\) for the anchor bit. Let \(\pi_r=\pi(\,\cdot\mid z=r)\).

For each \(i\), both events \(\{z=1,X_i=0\}\) and \(\{z=1,X_i=1\}\) have positive probability. The latter contains the full set. If the former were empty, maximality of \(p\) would imply identical columns.

Form two pools \(A,B\), each consisting of \(k\) blocks of \(L\) sites, each site carrying one \(F\)-word. A block is called zero if all its anchor bits are zero. Let \(D\subseteq F^{2kL}\) consist of the arrays having **at most one zero block in the two pools together**. This restriction is upward closed.

The observation \(f\) records the anchor vector of \(B\). If its block \(i\) is zero, it also records the entire vector of \(X_i\)-bits in pool \(A\). The observation \(g\) reverses \(A,B\). These are join-homomorphisms. For example, each extra bit of \(f\) can be encoded by the OR of the anchors in block \(i\) of \(B\) and the relevant bit of \(A\). When the block is nonzero those slots are constant ones. The graph of these maps is connected. All pairs of anchor vectors with no zero block occur, forming a complete bipartite core. Every extra label is adjacent to the opposite core because only one zero block is allowed.

## 3. A reference law with strict inequalities between distinct observations

Choose first \(L\) large and then \(\lambda>0\) small, with \(2k\lambda<1\). With probability \(1-2k\lambda\) allow no zero block. Give each of the \(2k\) individual choices of the unique zero block probability \(\lambda\). In any such mode use independent nonzero blocks whose anchor law is iid Bernoulli \(s\) conditioned on not being all zero, with
\[
 b=\frac{s}{1-(1-s)^L}=\frac{p}{1-\lambda}.
\tag{2}
\]
For \(L>1/p\), the left side is strictly increasing continuously from \(1/L\) to \(1\) as \(s\) increases from 0 to 1. At \(\lambda=0\) the solution approaches \(p\) as \(L\to\infty\). Given the anchors, choose all row words independently with law \(\pi_{z(x)}\) on their respective fibres. Denote this positive reference law on \(D\) by \(P_0\). Each site has the original marginal \(\pi\), because the chance that its own block is zero is exactly \(\lambda\).

We verify that the weight (1) for \(P_0\) increases strictly on any comparable pair on which at least one observation changes. Let \(D_0(a)\) denote the mass of a whole no-zero anchor vector \(a\) in one pool under the independent nonzero block law, and \(D_i(a)\) the corresponding mass with its block \(i\) fixed zero. Write \(K\) for the product of all the conditional row masses \(\pi_{z(x)}(x)\) in an array. In the no-zero mode the weight equals
\[
 \frac{1-2k\lambda}{1-k\lambda}
 \sqrt{D_0(a)D_0(b')}\ K ,
\tag{3}
\]
where \(a,b'\) are the anchor vectors of \(A,B\). This follows because the observed mass for the no-zero vector on either side is \(1-k\lambda\) times its conditional mass. A changed anchor multiplies the nonconstant part of (3) by
\[
 R=\sqrt{\frac{s}{1-s}}\frac{1-p}{p}>1
\tag{4}
\]
for all sufficiently large \(L\) and then small \(\lambda\). Here we used uniformity of \(\pi\), so every conditional row mass depends only on the anchor.

In the mode with block \(i\) of \(B\) zero, the weight equals
\[
 \sqrt{\frac{\lambda}{1-k\lambda}}\,
 \sqrt{D_0(a)D_i(b')}\ K\, R_i(y)^{-1/2},
\tag{5}
\]
where \(y\) is the vector of bits \(X_i\) in \(A\), and \(R_i\) its law in a pool with all blocks nonzero. Only labels in the image are used.

We check that \(R_i(y)\) is strictly decreasing as any one bit of \(y\) changes from zero to one. For the unconditioned experiment \(z\sim{\rm Bernoulli}(s)\) followed by a row from \(\pi_z\), let \(t_i=\Pr(X_i=1)\) and \(u_{i,r}=\Pr(z=0\mid X_i=r)\). The mass of one observed block with pattern \(v\) is
\[
 \prod_{\ell=1}^L t_i^{v_\ell}(1-t_i)^{1-v_\ell}\,
 \frac{1-\prod_{\ell=1}^L u_{i,v_\ell}}{1-(1-s)^L}.
\]
As \(s\to p\), \(t_i\to\pi(X_i=1)\le p<1/2\), and both \(u_{i,r}\) are bounded away from one by Section 2. Therefore the ratio after a bit changes from zero to one is at most
\[
 \frac{t_i}{1-t_i}\ \frac{1}{1-\max_r u_{i,r}^{L}}<1
\]
for sufficiently large \(L\) and small \(\lambda\), simultaneously for all \(i\). The blocks are independent. Together with (4) this proves strict increase within the mode in (5). The reversed mode has the same verification.

Finally, a comparison across modes can only go from a unique zero block to no zero blocks. With \(L\) fixed, (5) tends to zero as \(\lambda\downarrow0\), and every value in (3) tends to a strictly positive number. There are only finitely many arrays. Hence all cross-mode inequalities are strict for one sufficiently small positive \(\lambda\). This completes the verification.

## 4. Perturbing the one-site marginals

Take any centered function
\[
 d(x)=c_z(z(x)-p)+\sum_{i=1}^k c_i(X_i(x)-\pi X_i)
\]
in the span of the centered columns. We now produce a positive law \(P_\delta\) near \(P_0\) such that **every** row has marginal \(\pi(x)(1+\delta d(x))\).

Put \(d_r=\mathbb E_\pi[d\mid z=r]\), \(p_r=\pi(z=r)\). Change (2) by replacing \(p\) on its right side by \(p_1'=p(1+\delta d_1)\), keeping \(\lambda\) unchanged. Write \(b_1'=p_1'/(1-\lambda)\) and \(b_0'=1-b_1'\). Every site's new anchor probabilities are \(p_r'=p_r(1+\delta d_r)\). An unmodified site still uses the original law \(\pi_r\) conditional on its anchor. The following is the only change in conditional row laws.

When block \(i\) of one pool is zero, give every row of the *opposite* pool, independently conditional on its anchor \(r\), the law
\[
 \pi_r(x)\left(1+
 \frac{\delta c_i p_r}{\lambda b'_r}
       (X_i(x)-\mathbb E_{\pi_r}X_i)\right).
\tag{6}
\]
These are positive probability laws for sufficiently small \(|\delta|\), with a possible bound depending on \(F,L,\lambda,d\). Each row receives modification \(i\) with probability exactly \(\lambda\), and its anchor probabilities conditional on that mode are \(b'_r\). Its total mass at \(x\), with \(z(x)=r\), is thus
\[
 \pi_r(x)\left[p_r'+\delta p_r\sum_i c_i(X_i(x)-\mathbb E_{\pi_r}X_i)\right]
 =\pi(x)(1+\delta d(x)).
\]
The exact equality is important even though the permissible size of \(\delta\) may be tiny.

The new mass \(P_\delta\) is constant on each joint \((f,g)\)-fibre. Indeed the anchors and mode are recorded, and the only extra bits needed in (6) are also recorded. Hence the new weight in (1) stays constant on that fibre. For every comparable pair in distinct fibres, strictness at \(\delta=0\), finiteness, positivity and continuity ensure the required monotonicity for all sufficiently small \(|\delta|\).

## 5. Descent

Let \(d\) be the orthogonal projection of \(1_{\{\emptyset\}}/\pi(\emptyset)-1\) onto the span of the centered columns in \(L^2(\pi)\). For every bit \(X_i\), including the anchor,
\[
 \mathbb E_\pi[X_i d]=-\pi X_i.
\]
Thus the construction in Section 4 with small positive \(\delta\) gives every site the bit frequencies \((1-\delta)\pi X_i\). By the realization lemma one may approximate these at every coordinate simultaneously within \(\delta p/2\) in some finite union-closed family. Its maximum frequency is strictly below \(p\). Its nontriviality follows, for instance, from the positive target frequency of the anchor and a sufficiently small approximation error. This proves the theorem.

**What is unresolved.** The allowed size of \(\delta\) depends on the original family and may shrink rapidly. Applying strict descent repeatedly need not move a limit below any known universal bound. A dimension-free gain, or a different obstruction to a nonattained infimum, would be needed to finish Frankl's conjecture by this route.
