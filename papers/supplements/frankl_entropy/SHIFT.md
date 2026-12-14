# Regularization and a supplemental entropy comparison

**Research draft, 13 December 2026.** This note strengthens the conditional bound in [STABILITY.md](STABILITY.md). It relies on the local forecast comparisons (H) and (E) specified there from [Yang and Zhang, 10 December 2026](https://hexagonmath.org/2612.01098v1). The use of those preprint estimates still requires external verification. The new scalar inequality below has its own small, exact rational certificate.

**Conclusion under those inputs.** For a law \(P\) on a finite union-closed family \(\mathcal F\), if every coordinate frequency is at most \(c=.3888\), then
\[
 (1+g) H(P)\le\log|\mathcal F|,\qquad g=.00000283. \tag{1}
\]
Consequently every finite union-closed family containing a nonempty member has an element in at least \(.388801100304\) of its members, in particular strictly more than \(.3888011\). The increase over the cited frequency threshold is about one millionth. The structural target of (1) is the stability estimate for arbitrary laws. This does not settle the half-frequency conjecture.

## 1. Equalizing frequencies by two marked copies

It suffices to prove
\[
 d_*:=\max_{x\in\mathcal F}(-\log P(x))-H(P)\ge g H(P) \tag{2}
\]
for full-support laws with every coordinate frequency **equal** to \(c\). Repeated coordinates can then be identified without changing support size or atom probabilities. With distinct columns of equal frequency there are no proper incidence containments, so the initial maximal-incidence restriction of YZ removes nothing.

To prove sufficiency, take \(k\) independent copies of the family on disjoint ground sets and adjoin the empty set if it is missing. Take the input law
\[
 Q_k=(1-1/k)P^{\otimes k}+\frac{c}{2k}\operatorname{Unif}(\mathcal F^k\cup\{\varnothing\})
        +\frac{1-c/2}{k}\delta_{\varnothing}.
\]
It has entropy at least \((k-1)H(P)\). Each of the \(k\) rows has the same frequencies \(p_i'<c\). All atoms in this enlarged support have probability at least \(c/[2k(|\mathcal F|^k+1)]\).

For each original ground point \(i\), independently take a *pair* of marker bits shared by all rows. Write \(b_i=(c-p_i')/(1-p_i')\). The probabilities of marker states \(11,10,01,00\) respectively are
\[
 k^{-2},\quad b_i-k^{-2},\quad b_i-k^{-2},\quad 1-2b_i+k^{-2}.
\]
For all sufficiently large \(k\) these are positive and at least \(k^{-2}\), since \(c/(2k)\le b_i\le c<1/2\). Duplicate every column. The two output columns are the Boolean ORs of the original column with the respective marker bit. This map preserves union, hence the output support is union-closed. Both duplicate frequencies equal \(c\).

If no marker pair is \(11\), the AND of each pair of duplicate columns recovers the input. Conditional entropy given the independent markers therefore shows that the output has entropy at least \((1-n_0/k^2)(k-1)H(P)\), where \(n_0\) is the number of original ground points. The minimum output mass is at least \(k^{-2n_0} c/[2k(|\mathcal F|^k+1)]\), since every output has an input preimage. Apply (2), divide by \(k\), and pass to the limit to prove (1). The dilution argument in Section 4 of [STABILITY.md](STABILITY.md) then gives the claimed frequency. This weighted regularization needs no uniform regularization theorem. The OR-marker idea is related to [Peng's uniform regularization](https://hexagonmath.org/2612.00255v1), which also has to correct integer counts.

## 2. A second combination of cross entropies

Work now at common omission probability \(s=1-c=.6112\). Use the notation, random priorities, common-trace experiment, and optimized exterior gates of [STABILITY.md](STABILITY.md), including its cross-entropy surpluses \(S\) and the four-experiment sum \(\mathcal S\). Set
\[
 \gamma=2s-1,\quad \ell=.1,\quad \tau=.0032,\quad
 \theta=\frac{1/2-s^2}{s-s^2}-.014,\quad r=1-\theta.
\]
Combine the two experiments
\[
 \mathcal B=(1+\ell)S(Z)+\gamma S(W)\le(1+\ell+\gamma)d_* .
\]
The following is a lower bound on that same expression:
\[
 \mathcal B\ge -.0039 n+.022 H_1+.00695 H_2+.0065 H_F,\tag{3}
\]
where \(n=|V|\) and \(H_1,H_2,H_F\) sum the input entropies of their respective exterior tiers. The case \(V=\varnothing\) is already covered by the ordinary independent comparison (4) in the companion note.

### Exterior contribution

Let \(e=e_i\), \(D=2se-u_i\), \(P_+=P_i^+\). The exterior contribution is at least
\[
 (1+\ell)(u_i-e)+\gamma(P_+-e)
 =\ell\gamma e+\gamma P_+-(1+\ell)D.
\]
Use \(D\le\kappa P_+\), with \(\kappa=.192\) on the first tier and \(.216\) on the other two. These bounds are the gate inequalities from YZ Appendix B.2, Step 5. At \(m=s\), the inflated factors there are at most \(.21576(.38880/.38865)\) and \(.215668(.38880/.38872)\), both below .216. Also \(D\le(\gamma-\xi)e\), with \(\xi=.046,.00559,.00005\) on the three tiers by the companion note. Thus the coefficient of \(e\) is at least
\[
 \min\{\ell\gamma,\ (\gamma/\kappa-1-\ell)(\gamma-\xi)+\ell\gamma\}.
\]
This follows by minimizing the two linear bounds where they meet or at zero gate. It gives the three exterior coefficients of (3).

### Retained contribution

The independent part at any retained site is at least \(u-e\). For early reads use the elementary bound \(u-e\ge-.0074\), by \(u/e\ge s(1+\sqrt5)/2\), \(e\le h(s)\). For the common experiment, the entropy of its high word decomposes into entropy conditional on the copy mask plus mutual information with the mask. The mask entries are independent, so this mutual information is at least the sum of the individual mutual informations between each mask entry and its corresponding output bit.

For a given site, conditional on its not being copied, let \(Q\) be its omission forecast on the preceding input word at a fixed late read. After conditioning on the common trace, two copies \(Q,Q'\) are independent with the same conditional law. Write
\[
 v=\mathbb E[QQ'], \qquad u_C=\mathbb E h(QQ').
\]
Average \(v\) over the late choices to obtain \(\bar v\). This is the omission mean of the late output bit, whereas a copied bit has mean \(s\). The mutual information just described equals
\[
 R(\bar v)=h(\theta s+r\bar v)-\theta h(s)-r h(\bar v).
\]
The function is convex in \(\bar v\), by the binary entropy second derivative. Put \(Y_0=.39\),
\[
 k=h'(Y_0)-h'(\theta s+rY_0),\qquad R_0=R(Y_0)+rkY_0.
\]
Then \(R(\bar v)\ge R_0-rk\bar v\). The conditional entropy comparison from late reads contributes at least \(r\mathbb E_{\rm late}(u_C-e)\). The copied entropy cancels the input at early reads. Thus it suffices at each fixed late history law to prove
\[
 -\theta(1+\ell).0074+\gamma R_0
 +r\big[(1+\ell)u+\gamma(u_C-kv)-(1+\ell+\gamma)e\big]\ge-.0039,
 \tag{4}
\]
where \(e=\mathbb E h(Q)>.295\), \(\mathbb E Q=s\), and \(u\) is computed from **unconditionally** independent copies of the same forecast law.

## 3. A single common-cell minorant

Set \(F(z)=h(z)-kz\), \(t=\sqrt{.38}\). Let \(z_t\) be the larger root of \(F(z_t^2)=t^2\), which exists since \(F(.4)>.38\). Use the minorant of YZ Lemma 8.23 in the form
\[
 L(x)=\begin{cases}
 2t\sqrt{F(x^2)}-t^2 & 0\le x\le z_t,\\
 F(x^2)&z_t<x\le1.
 \end{cases}
\]
Then \(u_C-kv\ge\mathbb E L(Q)\). Here is a direct verification. For a fixed common cell and specified conditional mean, the functional \(\mathbb E F(QQ')-\mathbb E L(Q)\) is concave in the law. Indeed, the expansion
\[
 h(z)=-z\log z+z-\sum_{n\ge2}\frac{z^n}{n(n-1)}
\]
leaves only negative multiples of squared moments as nonlinear terms for two independent draws at fixed mean. On a fixed finite support the minimum is attained at a law supported on at most two points. For \(x\le y\le z_t\), we have \(F(xy)\ge\sqrt{F(x^2)F(y^2)}\). To check this, \(e^w F(e^{-w})=1-k+w-\sum_{j\ge1}e^{-jw}/[j(j+1)]\) is concave, and its logarithm is concave wherever it is positive. Endpoints follow by continuity. Consequently
\[
 F(x^2)+F(y^2)-2F(xy)\le
 (\sqrt{F(x^2)-L(x)}+\sqrt{F(y^2)-L(y)})^2 .
\]
The inequality persists for \(y\ge z_t\) since the left side decreases there for \(y\ge x\), by differentiating and using that \(pF'(p)\) decreases beyond the maximizer of \(F\) and is nonnegative before it. If \(x>z_t\), start at \(y=x\). Weighting this inequality for the two atoms gives a lower bound by a square for the functional. Average over cells.

For the numerical reduction we also need concavity of \(L\). The upper branch is concave and the derivatives agree at the join. For the square-root branch the sign of the second derivative is that of
\[
 F'(z)[-\log(1-z)]-2F(z)/(1-z),\qquad z=x^2.
\]
This is nonpositive when \(F'\le0\). Otherwise use \(-\log(1-z)\le z/(1-z)\) and \(zF'(z)\le F(z)\).

## 4. Rational verification of (4)

The calculation in [shifted_certificate.py](shifted_certificate.py) uses nodes \(x_i=i^2/(i^2+(68-i)^2)\), \(0\le i\le68\). Round each forecast independently to adjacent nodes preserving its conditional mean. Concavity of \(L\) and separate concavity of \(h(xy)\) lower-bound the original two positive terms by their rounded values. The entropy loss is at most \(.00045\). On an interior interval \([a,b]\) the usual interpolation remainder is bounded by \((b-a)^2/[8\min(a(1-a),b(1-b))]\). On the endpoint interval of length \(d\) the singular part has chord error at most \(d/\mathrm e\le d/2\) and the regular part at most \(d^2/[8(1-d)]\). The program verifies these bounds individually.

Replace the rounded entropy coefficients by rational upper bounds \(H_i^+\). The rounded law obeys mass one, mean \(s\), and \(\sum_i w_i H_i^+\ge .295-.00045\). Use \(\sum_i w_i H_i^+ + .00045\) for the negative entropy term of (4). The resulting expression, keeping the exact product kernel for this argument, is concave at fixed mean by the series above. It suffices to check all vertices of this relaxed polytope. These consist of feasible pairs bracketing \(s\) and triples with the entropy constraint tight. The upper entropy entries themselves are checked strictly concave on the mesh. Thus an outer pair above the entropy threshold needs no inserted third atom, and all other candidate weights follow by solving the three linear equations. The enumeration uses exact rationals. Only when evaluating a vertex do we replace the positive terms by directed lower bounds. This order avoids any concavity assumption about a rounded kernel.

The [verification log](shifted_certificate.log) gives 757 feasible pairs and 12,307 triples. Their respective lower bounds exceed \(-.003596\) and \(-.003528\). This proves (4) and (3).

## 5. Conclusion

Add \(\tau\mathcal B\) to the comparison of Section 2 of [STABILITY.md](STABILITY.md). Every site is in the low-mean range since all means equal \(s\). Thus, writing \(C=B+L+1+\tau(1+\ell+\gamma)\) with \(L\) here denoting the scalar 2.12392 of the companion note, we obtain
\[
 C d_*\ge (.0000364-.0039\tau)n+.022\tau H_1+
 \left(\frac{.0000040593}{.295}+.00695\tau\right)H_2+
 \left(\frac{.00001237}{.350}+.0065\tau\right)H_F .
\]
Since \(H_V\le n h(s)<.669n\), each entropy coefficient after dividing by \(C\) is greater than \(g=.00000283\). This proves (2), and the marked-copy argument gives (1). As in the companion proof, mixing the uniform law on \(k\) copies with the empty member and sending \(k\to\infty\) gives the frequency bound.
