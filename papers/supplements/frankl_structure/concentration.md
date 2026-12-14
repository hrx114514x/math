# What a sequence approaching a sub-half optimum must look like

This note strengthens [the finite descent theorem](strict-descent.md) by keeping track of all constants for bounded lists of controls. The observation functions and the spectral realization lemma are those in that note. Write \(X_i\) for column \(i\) of a uniformly sampled word, and \(p_i=\mathbb E X_i\).

## Theorem

If finite union-closed families with nonempty union have maximum frequencies \(p\to c_*<1/2\), then for each fixed \(\tau>0\)
\[
 \min_{w\in\mathcal P(T_\tau)}
 \operatorname{Var}\left(\sum_{i\in T_\tau}w_i X_i\right)
 \longrightarrow0,\qquad T_\tau=\{i:p_i\ge p-\tau\}.
\tag{1}
\]
Here \(\mathcal P(T)\) is the simplex on \(T\). In fact one can let the widths tend to zero sufficiently slowly along the sequence. There is no requirement that the number of columns be bounded.

This does not contradict the existence of a limiting sequence. For example, averaging over independent copies makes a convex combination of their scores concentrate. The point is that (1) must hold along *every* minimizing sequence and inside each fixed near-maximal window.

## Reduction to a bounded list

It suffices to consider \(p\in[a,b]\subset(0,1/2)\), using any known positive lower bound for \(c_*\), and \(\tau<a/2\). Suppose the variance in (1) were at least \(\eta>0\) along a subsequence. In \(L^2\) let \(V\) be the element of smallest norm in the convex hull of the vectors \(X_i-p_i\), \(i\in T_\tau\). Differentiating the squared norm on the segments from \(V\) to a vertex shows that
\[
 \mathbb E[X_i V]\ge\mathbb E[V^2]\ge\eta,\qquad i\in T_\tau.
\]
Average \(m\) independent random vertices from a convex representation of \(V\). The expected squared norm of the approximation error is at most \(1/m\). Hence for some list of \(m\) near-maximal columns, with repetitions allowed, the centered average \(V'\) satisfies
\[
 \mathbb E[X_i V']\ge \eta/2\quad(i\in T_\tau)
\tag{2}
\]
as soon as \(1/\sqrt m<\eta/2\), by Cauchy–Schwarz. The number \(m\) depends only on \(\eta\).

Use a maximal column as anchor \(z\), and use the list of \(m\) columns as the target list of the two-pool construction. In this argument targets are allowed to coincide, even with the anchor. Each target is in \([a/2,b]\) in marginal probability. The desired score is \(d=-V'\), bounded by one in absolute value. The site-law computation in Section 4 of the descent proof still applies with this list and this score. It did not require all columns to be observed.

## A correction for extremely rare joint events

We give the estimates needed to make the cost depend only on \(a,b,m,\eta,\tau\). The earlier proof took a minimum over a fixed finite family. Such a minimum could tend to zero when two target and anchor columns almost exclude one another.

Use block length \(L\). Put \(s=s_{\lambda,0}\) for the *unperturbed* solution of (2) of the descent proof, and sample one target bit under the unconditioned anchor experiment with parameter \(s\). Let \(t_i\) be its mean. Write \(R_i\) for the true law of its vector in an all-nonzero pool and \(J_i\) for the iid Bernoulli \(t_i\) law on this vector of length \(mL\). For \(L\) large and \(\lambda\) small, \(s\) and all \(t_i\) stay in a fixed compact subinterval of \((0,1/2)\). Indeed \(s\) approaches \(p\) uniformly as first \(L\to\infty\) at \(\lambda=0\), with the analogous uniform estimate for small \(\lambda\), and \(|t_i-p_i|\le|s-p|\).

Define
\[
 M_i(y)=\frac{R_i(y)}{J_i(y)}.
\]
It is positive on the actual image, and
\[
 0\le M_i\le(1-(1-s)^L)^{-m},\qquad
 \mathbb E_{R_i}|M_i-1|\le C_m(1-s)^L.
\tag{3}
\]
For the first bound, \(R_i\) is obtained by conditioning on the event that all anchor blocks are nonzero, which has probability \((1-(1-s)^L)^m\). For the second, use the first bound and
\(\mathbb E_{J_i}|M_i-1|=2\|R_i-J_i\|_{\rm TV}\le2m(1-s)^L\). In particular \(M_i\le2\) for all sufficiently large \(L\).

Starting from the reference law \(P_0\) on the two pools, multiply each active-mode mass by \(M_i(y)\), leaving the no-zero mode unchanged, then normalize. Denote the result by \(\widetilde P_0\). No mass on the domain is lost. A common normalization has no effect on the spectral weight (1) of the descent proof, so unnormalized masses may be used in computing it.

A no-zero anchor label in either observed marginal has its unnormalized mass multiplied by a factor \(1+O_m(\lambda)\), **uniformly in the label**. Indeed, given this pool's no-zero anchor vector, the contribution before modification from each active opposite block is exactly \(\lambda\) times the anchor-vector mass of that pool. Each such summand is multiplied conditionally by a number in \([0,2]\). The unchanged no-zero contribution alone has coefficient \(1-2m\lambda\). An active label, in contrast, has its mass multiplied by exactly \(M_i(y)\). Substitution in (5) of the descent proof thus replaces
\[
 R_i(y)^{-1/2}\quad\hbox{by}\quad
 \frac{M_i(y)}{\sqrt{R_i(y)M_i(y)}}=J_i(y)^{-1/2}
\tag{4}
\]
up to a uniform multiplicative \(1+O_m(\lambda)\) from the opposite label. Formula (3) of that proof also changes only by such a multiplicative factor.

Consequently all comparisons within a mode that change the observations have a multiplicative gap above one depending only on \(a,b,m\), for all sufficiently large \(L\) and sufficiently small \(\lambda\). This follows from (4) of the descent proof for changed anchors and from \(\sqrt{(1-t_i)/t_i}\) for changed targets. It is harmless that a vector may have very small probability under \(R_i\). The lower bound for the independent mass \(J_i(y)\) depends only on \(a,b,m,L\). Across modes, the ratio of an active weight to a no-zero weight is at most \(C_{a,b,m,L}\sqrt\lambda\). To see uniformity in the size of the family, in the formula for \(K\) in the descent proof each conditional atom mass is \(1/(|F|p_r)\). The common factor \(|F|^{-2mL}\) cancels, and every other factor or reciprocal is bounded using \(a,b,m,L\) and (4). Thus shrinking \(\lambda>0\) after fixing \(L\) ensures a fixed multiplicative gap on all required comparisons.

## Uniform perturbation

Now form \(P_\delta\) from Section 4 of the descent proof with
\[
 \delta=\gamma\lambda/L,
\]
and multiply by exactly the same functions \(M_i\) on active modes as above, followed by normalization. The law before multiplication \(P_\delta\) differs from \(P_0\) by a pointwise ratio between \(\exp(-C\gamma)\) and \(\exp(C\gamma)\), with \(C\) depending only on \(a,b,m\). To verify this, the derivative of \(s/(1-(1-s)^L)\) tends uniformly to one on the compact anchor interval, so the change in \(s\) is \(O(\delta)\). Each conditional anchor block contributes \(O(L\delta)\) in log likelihood. In (6) of the descent proof the absolute change of each conditional mass ratio is \(O(\delta/\lambda)\), and there are at most \(mL\) modified sites. All these bounds hold for fixed sufficiently small \(\gamma>0\).

After multiplication, the same pointwise bound holds between the two unnormalized modified laws and between their corresponding observed marginals. Thus their spectral weight ratio is between \(\exp(-2C\gamma)\) and \(\exp(2C\gamma)\). Take \(\gamma\) small enough, depending only on the fixed multiplicative gap and \(a,b,m\). All strict comparisons persist. Within any joint observation fibre the weight remains constant because all the extra factors depend only on the observations.

By (3) and the pointwise bound, the total variation error in replacing \(P_\delta\) by the normalized modified law is at most
\[
 C'_{a,b,m}\lambda(1-s)^L .
\]
This is because the reference probability of each active mode is \(\lambda\), there are only \(2m\) modes, and normalizing changes total variation by at most a constant times the \(L^1\) error. Choose \(L\) large enough that this error is at most \(\eta\gamma\lambda/(8L)\), then choose \(\lambda\) small enough to meet the cross-mode requirement and ensure \(\delta\ll\tau\). There is no circular dependence. The within-mode gap and the constant \(\gamma\) were uniform for all sufficiently large \(L\), and the cross-mode gap can be made at least two by reducing \(\lambda\).

By (2), all near-maximal columns have decreased by at least \(3\eta\delta/8\), and all others stay below \(p-\tau/2\). The spectral realization lemma now gives an ordinary union-closed family with maximum frequency reduced by a positive amount depending only on \(a,b,\eta,\tau\). This contradicts convergence to the infimum and proves (1).

## Consequence for the kth most frequent distinct column

Suppose \(c_*<1/2\). In any sequence of families with \(p(F)\to c_*\), the \(k\)-th most frequent **distinct incidence column** exists eventually and has frequency tending to \(c_*\), for every fixed \(k\).

To prove this, first merge identical columns. For any fixed \(0<\tau<c_*\), it suffices to show that the number of columns of frequency at least \(c_*-\tau\) tends to infinity. Suppose not, and pass to a subsequence where this number is at most \(K\), choosing the smallest possible finite \(K\) among all such counterexamples to this statement, with the window width free to change. Necessarily \(K\ge1\).

Apply (1) inside the narrower near-maximal window \(p(F)-\tau/2\). For sufficiently large indices every column in this window has frequency at least \(c_*-\tau\). We obtain scores \(W=\sum w_i X_i\) with \(\operatorname{Var}(W)\to0\) and some coordinate \(i\) of weight at least \(1/K\). The fraction of rows for which \(|W-\mathbb E W|\ge1/(3K)\) tends to zero. Any pair of distinct rows differing only at \(i\) has at least one such exceptional row, since the difference in score is at least \(1/K\). These pairs are disjoint.

Project away \(i\). The image is union-closed and the number of lost rows is \(o(|F|)\). The sizes \(|F|\) tend to infinity by the strict descent theorem and discreteness of the possible frequencies at bounded size. Thus the projected families are nontrivial eventually. Their remaining column frequencies change by \(o(1)\) uniformly in the columns, as seen by retaining one representative per image. Their maxima still tend to \(c_*\) by the definition of the infimum. But the window \(c_*-\tau/2\) now contains at most \(K-1\) columns, a contradiction.

This statement concerns sequences minimizing the **largest** frequency, under the hypothesis \(c_*<1/2\). It does not give a bound at \(c_*\) for arbitrary families of large cardinality. For context, [Das and Wu](https://arxiv.org/abs/2412.03862) study the unconditional \(k\)-th frequency problem.
