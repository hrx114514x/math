# A channel version of the phase-union construction

This note extends the finite block construction from the parallel Frankl review. It is independent of the spectral construction.

Let \(F\) be union-closed with \(\emptyset\in F\), \(L=\log|F|>0\), and \(\pi\) uniform. For any probability law \(Q\) on \(F\), write
\[
H^\uparrow(Q)=\max_{R\succeq Q}H(R),
\]
where \(R\succeq Q\) means there is a coupling \(X\subseteq Y\) with \(X\sim Q\), \(Y\sim R\). This is a finite compact optimization.

Consider a finite signal \(Z\) drawn jointly with \(X\sim\pi\). Write \(Q_z=\mathcal L(X\mid Z=z)\) for its positive-probability posterior laws. Require for each \(z\) that the support \(D_z\subseteq F\) be union-closed and the mass function \(Q_z\) be nondecreasing on \(D_z\) under inclusion. Define
\[
 J=2\mathbb E[L-H^\uparrow(Q_Z)]-I(X;Z)
   =\mathbb E[L+H(Q_Z)-2H^\uparrow(Q_Z)] .
\tag{1}
\]

**Proposition.** If \(J>0\), then
\[
 c_*\le p(F)\left(1-\frac{J^2}{32L^2}\right).
\]
In fact the same argument, using \(I(X;Z)\) to bound the collision cost, yields
\[
 c_*\le p(F)\left(1-\frac{J^2}{32L\,I(X;Z)}\right).
\tag{2}
\]
Here \(c_*\) is the infimum over nontrivial finite union-closed families. Any dimension-free positive lower bound for \(J/L\) on families with maximum frequency bounded away from one half from below would settle Frankl's conjecture.

## Conditional blocks

For each \(z\) and block length \(m\), round \(Q_z\) on its own support to a rational type \(Q_{z,m}\) with denominator \(m\), preserving its order. This can be done by rounding each count down and allocating the remaining units to the largest fractional parts, breaking ties in favor of larger masses and then along a reverse linear extension. If a lower count becomes equal to a larger count, monotonicity still holds. All masses on the support are positive for sufficiently large \(m\).

In \(D_z^m\) take the upward closure \(B_z\) of the exact type class. It is union-closed. The increasing-weight argument in [Peng, Section 9](https://hexagonmath.org/2612.00255v1) gives
\[
 m^{-1}\log |B_z|\to H(Q_z),\qquad
 \mathcal L(\text{a site in a uniform member of }B_z)\to Q_z .
\]
Briefly, the type class has size at least \(\exp(mH(Q_{z,m})-O(\log m))\). Every word above this class has product mass at least \(\exp(-mH(Q_{z,m}))\), so uniform counting on \(B_z\) has probability ratios at most polynomial in \(m\) relative to that product law. Use concentration and site symmetry.

Let \(A_z\) be its upward closure in \(F^m\). Any word in \(A_z\) has type \(R\succeq Q_{z,m}\) by pairing coordinates with an underlying word from the original type class. Hence
\[
 \limsup_m m^{-1}\log |A_z|\le H^\uparrow(Q_z)
\]
by type counting and compactness of the joint couplings. No assertion that \(B_z\) itself is upper in all of \(F^m\) is needed.

## Combining modes

Besides the labels \(z\), use a free label \(*\) with \(B_*=A_*=F^m\) and an empty label \(0\) with \(B_0=\{\emptyset^m\}, A_0=F^m\). Put \(I=I(X;Z)\), \(D=\mathbb E[L-H^\uparrow(Q_Z)]\). Since \(H^\uparrow(Q_z)\ge H(Q_z)\), we have \(0<J=2D-I\le I\le L\) and \(D\le I\).

Give the conditional labels total probability \(\alpha=J/(8I)\) in their actual proportions. Give the empty label probability \(\tau=\alpha J/(4L)\) and the free label probability \(1-\alpha-\tau\). The entropy loss from free blocks in one mode tends to \(\alpha I+\tau L\). At a position with two independent mode labels the product of their upward shadows is not needed. It suffices that the output belongs to their **intersection**. In particular the expected loss is at least \(2\alpha(1-\alpha)D\), using only positions where exactly one label is a conditional label. This strictly exceeds the single-mode loss, because
\[
 2\alpha(1-\alpha)D-\alpha I-\tau L
 \ge \alpha(J-2\alpha I-J/4)=\alpha J/2>0 .
\]

For a deterministic realization take a large fixed number \(r\) of modes, round the probabilities to multiples of \(1/r\), and use as block positions all distinct permutations of a multiset with these \(r\) labels in their rounded counts. Mode \(j\) takes the \(j\)-th letter at every position. All modes therefore have the same counts, and at every position, a uniform mode has the desired rounded law. For any two distinct modes, the empirical pair law is sampling without replacement and tends to the independent pair law as \(r\to\infty\). The strict entropy gap persists for all large fixed \(r\) and then all sufficiently large \(m\).

Each mode is a product of its \(B\)-blocks. For each pair of modes also include the product of the intersections of the two \(A\)-blocks, position by position. The enlarged family is union-closed. The union of words from different modes lies in the corresponding intersection product, and each intersection product is upward in the ambient product. Overlaps of the single modes are covered by these same products. The strict entropy gap implies that the total size of the intersection products divided by a single mode size tends to zero at fixed \(r\). Thus uniform counting is asymptotically the equal mixture of the single modes at every site. There is at least one free block per mode for large \(r\), so the families are nontrivial.

After letting the rounding error go to zero the marginal vector is \((1-\tau)\) times that under \(\pi\), by the posterior identity \(\mathbb E Q_Z=\pi\). This proves (2).

## Checks and examples

For the signal \(Z=X_i\) at a bit of probability \(0<p_i<1/2\), the 1-fibre is upper, the 0-fibre is lower, and uniform conditioning on the 0-fibre is dominated by the unconditional law only if there is a suitable stochastic coupling. No such coupling need be assumed. Using just \(H^\uparrow(Q_0)\le L\) gives
\[
 J\ \ge\ p_i\log(1/p_i)-(1-p_i)\log(1/(1-p_i))>0 .
\]
For positivity, the function on the right is strictly concave between 0 and \(1/2\), with zero endpoint limits. This already gives a gain of order \(1/\log|F|\) for a maximum frequency in a compact subinterval of \((0,1/2)\).

For a non-projection class of channels, let \(Z\) reveal a random subset of the zero coordinates of \(X\), independently revealing each zero with probability \(r\in(0,1)\). Each posterior is supported on words avoiding the revealed bits and proportional there to \((1-r)^{-|x|}\). This satisfies the proposition's hypotheses. More generally, it suffices to have a posterior supported on a closed subfamily and increasing there. A proof that these channels can always achieve positive surplus proportional to \(L\) is still missing.

## Explicit bound from one bit

For the single-bit signal write \(q=p_i\), \(a=\log(1/q)\), \(b=\log(1/(1-q))\), \(j=qa-(1-q)b\). One can retain the collision term exactly. Use the 1-fibre with probability \(\alpha q\), the 0-fibre with probability \(\alpha(1-q)\), the singleton empty word with probability \(\tau\), and the full family otherwise. In the independent-pair limit the probability of at least one 1-fibre is \(2\alpha q-\alpha^2q^2\). Its shadow is the 1-fibre itself. All other shadows are unrestricted, so the strict gap condition is exactly
\[
 \tau L<\alpha j-\alpha^2 q^2a,\qquad
 0\le\alpha,\quad0\le\tau,\quad\alpha+\tau\le1.
\]
Consequently
\[
 c_*\ \le\ p(F)\left(1-
 \sup_{0\le\alpha\le1}\min\{1-\alpha,(\alpha j-\alpha^2q^2a)/L\}\right).
\]
The supremum is interpreted by taking strictly feasible parameters tending to it. The observed coordinate may be any one of frequency \(q\in(0,1/2)\). Thus the construction lowers the original maximum whenever a single coordinate lies strictly between zero and one half, even if that coordinate is not maximal.

The script [check_modes.py](check_modes.py) checks the finite pair counts by exact integer powers in a five-row example with a low coordinate and a high centre. Its [log](check_modes.txt) does not rely on simulating all permutations of a thousand labels.
