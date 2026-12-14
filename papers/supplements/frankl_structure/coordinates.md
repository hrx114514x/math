# Continuous coordinate discounts and a strict endpoint

This note is independent of the random construction in [the transfer theorem](transfer.md). It allows arbitrary nonnegative real discounts on individual bits. Write \(h\) for binary entropy in nats and \(\rho=(3-\sqrt5)/2\).

**Theorem.** Suppose \(F\) is a finite, nonempty, union-closed family, \(a_i\ge0\), and \(X\) maximizes
\[
\Psi(X)=H(X)-\sum_i a_i h(p_i),\qquad p_i=\Pr(i\in X)
\]
over laws on \(F\). If \(B=\Psi(X)>0\), then \(\max_i p_i>\rho\). This holds for every maximizing law, with unrestricted dependence among the bits.

**Proof.** Assume \(p_i\le\rho\) throughout and discard coordinates of zero probability for the computations. Maximality under conditioning on any coordinate set \(S\) gives
\[
 H(X_S)\ge\sum_i a_i I(X_i;X_S)\ge\sum_{i\in S}a_i h(p_i).
\]
In fact \(B\) is at least the average of \(\Psi\) over the conditional laws, yielding the first inequality by subtraction. Let \(q_i=2p_i-p_i^2\), \(k_i=h(q_i)/h(p_i)\ge1\). Order the bits by nonincreasing \(k_i\) and put
\[
e_i=H(X_i\mid X_{<i})-a_i h(p_i).
\]
Every prefix sum \(s_i=\sum_{j\le i}e_j\) is nonnegative by the displayed inequality, and the final sum is \(B\).

Take an independent copy \(X'\), and set \(U=X\cup X'\). Conditioning on both pasts rather than only the union's past, and applying [Sawin's Lemma 3](https://arxiv.org/pdf/2211.11504) to the two iid conditional probabilities of the current bit, gives
\[
 H(U_i\mid U_{<i})\ge k_i H(X_i\mid X_{<i}).
\]
Consequently, writing \(r\) for the number of active bits,
\[
\Psi(U)\ge\sum_{i=1}^r k_i e_i
=k_r B+\sum_{i<r}(k_i-k_{i+1})s_i\ge B .
\]
The union belongs to \(F\), so it is also a maximizer.

Let \(P,Q\) denote the laws of \(X,U\), respectively. For a maximizer supported on a face of the probability simplex, stationarity within that face gives, for every atom \(x\) of positive mass,
\[
 P(x)=e^{-B}\prod_{i=1}^r p_i^{a_i x_i}(1-p_i)^{a_i(1-x_i)}.
\]
Here \(x_i\) is the indicator of \(i\in x\). This follows by varying the mass between two support atoms and subtracting their derivatives. The normalizing constant follows by averaging the logarithm. The same formula holds for \(Q\) with \(q_i\) in place of \(p_i\). Zero coordinates are unchanged.

Take a set \(x\) minimal under inclusion in the support of \(P\). Its only union decomposition by support members is \(x\cup x\), so \(Q(x)=P(x)^2>0\). The two stationarity equations give
\[
1=\frac{Q(x)}{P(x)^2}
=e^B\prod_{i\in x}\left(\frac{2-p_i}{p_i}\right)^{a_i}
\ge e^B>1,
\]
a contradiction. The comparison at a minimal atom does not require the two supports to be equal. This finishes the proof.

## Norm formulation

For positive \(a_i\) define
\[
Z(t)=\sum_{x\in F}\prod_i [t_i^{x_i}(1-t_i)^{1-x_i}]^{a_i}.
\]
For zero discounts use a constant factor one. The entropy variational formula for a finite sum, optimized first over \(t\in[0,1]^n\) and then over the law on \(F\), yields \(\max_t Z(t)=e^B\). If all discounts are positive, every maximizing \(t\) equals the marginal vector of the corresponding normalized summands. Therefore, whenever \(\max_t Z(t)>1\), every maximizer satisfies \(\max_i t_i>\rho\). Positivity of \(B\) matters. For one unrestricted bit with discount one, \(Z(t)=1\) for every \(t\).

The theorem does not move the one-half conjecture's known constant. Its strict endpoint and unrestricted real discounts are conclusions for this particular entropy objective.
