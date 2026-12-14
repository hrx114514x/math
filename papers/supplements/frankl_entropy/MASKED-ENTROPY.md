# Masked prefixes and entropy growth under coordinatewise intersection

Research note, 13 December 2026. The result below is a distribution-free entropy inequality. The application rules out one particular family of asymptotic profiles from a relaxation of Frankl's problem. No universal improvement of the frequency constant or resolution of the conjecture is asserted. Independent review and a fuller prior-art search are warranted.

## 1. A hidden part of the second history

Use natural logarithms and write \(h(x)=-x\log x-(1-x)\log(1-x)\). Let \(X,Y\) be independent copies of any random vector in \(\{0,1\}^n\), and put \(Z_i=X_iY_i\). The coordinates are read in an arbitrary fixed order. Let \(P_i\) be the preceding coordinates and put

\[
x_i=\Pr(X_i=1\mid X_{P_i}),\qquad y_i=\Pr(Y_i=1\mid Y_{P_i}),\quad
M=\{j:X_j=1\}.
\]

In the entropy chain for \(Z\) disclose the first input history, leaving the second history partly unknown. Write
\[
z_i=\Pr(Y_i=1\mid X_{P_i},Z_{P_i}).
\]
For fixed \(X_{P_i}\), this is exactly the posterior from \(Y_{P_i\cap M}\). In particular \(z_i=\mathbb E[y_i\mid X_{P_i},Z_{P_i}]\). The two current bits are conditionally independent given this information. Thus
\[
H(Z)\ \ge\ \sum_i\mathbb E h(x_i z_i)\ \ge\ G:=\sum_i\mathbb E h(x_i y_i).
\tag{1}
\]
The last expression is the usual independent-input chain lower bound. Below we give a quantitative improvement using only the input entropy profile and marginal posterior laws.

For a deterministic subset \(S\), let \(H_S=H(Y_S)\). Define the weighted gap
\[
\Delta=\mathbb E_M H_M-\sum_i s_i H(Y_i\mid Y_{P_i}),\qquad s_i=\Pr(X_i=1).
\]
Here \(\mathbb E_M H_M=H(Y_M\mid M)\). By chain expansion,
\[
\Delta=\sum_i\mathbb E\big[x_i\{h(z_i)-h(y_i)\}\big]\ge0. \tag{2}
\]
Indeed, \(x_i\) can be replaced by \(1_{i\in M}\) when averaging any function of \(X_{P_i}\) and the whole independent vector \(Y\). For each realized mask the first term then reads out the entropy on precisely those coordinates. Jensen's inequality gives nonnegativity, even term by term.

## 2. A quantitative theorem with two truncation parameters

For \(0\le a<1\) and \(0<b<1\), set
\[
c=\frac{1-b}{1-ab},\qquad L_b(v)=
\begin{cases}0&v\le b,\\
v\log(v/b)+(1-v)\log((1-v)/(1-b))&v>b.
\end{cases}
\]
Endpoint values use continuity. Define \(B=\sum_i s_i\mathbb E L_b(y_i)\) and \(A=(\log 2)\sum_i\mathbb E[x_i1_{x_i<a}]\).

**Theorem 1.** For the specified order,
\[
H(Z)\ \ge\ G+c\,[\Delta-A-B]_+.\tag{3}
\]

**Proof.** When \(x\ge a\) the function
\[
u\longmapsto h(xu)-cx\big[h(u)+L_b(u)\big]
\]
is concave. Up to \(b\) this follows from \((1-u)/(1-xu)\ge (1-b)/(1-ab)\), by taking two derivatives. Above \(b\), \(h+L_b\) is affine, and the first derivatives match at the join. The function is also concave at \(x=0\), when it is constant. Apply Jensen conditionally at each step with \(x=x_i\) and conditional mean \(z_i\). The resulting correction for \(L_b\) is bounded below by \(-cx_i\mathbb E[L_b(y_i)\mid X_{P_i},Z_{P_i}]\). On the exceptional event \(x_i<a\), use ordinary concavity in (1) and charge at most \(cx_i\log2\) for the omitted positive gap. Average and use independence of \(x_i,y_i\), then (1) and (2). This proves (3).

The loss for small \(x_i\) may also be charged continuously. Replacing \(A\) by
\[
A'=b(\log 2)\sum_i \mathbb E\frac{x_i(a-x_i)_+}{1-bx_i}
\tag{4}
\]
is valid. On \(x_i<a\) one can take the smaller coefficient \(c_i=(1-b)/(1-bx_i)\), then charge \((1-c_i/c)x_i\log 2\). This makes (3) stable under convergence to a law with an atom exactly at \(a\).

## 3. The entropy deficit of a random mask

Let
\[
D(S)=\sum_{i\in S}h(s_i)-H_S,\quad D(t)=\mathbb E D(T_t)
\]
where \(T_t\) includes every site independently with probability \(t\). The notation \(D(1)\) refers to the full set. Adding a coordinate increases the set function by a mutual information in \([0,h(s_i)]\).

Give each coordinate an independent uniform priority \(t_i\in[0,1]\) and read in increasing order. All expectations involving forecasts now include the priorities. Choose any measurable \(b_0:[0,1]\to[0,1]\) and let \(\beta=\int_0^1 b_0(t)\,dt\). Define
\[
C=\sum_i h(s_i)\mathbb E(x_i-b_0(t_i))_+ .
\]

**Theorem 2.** If \(s_i=s\) for all \(i\), then
\[
H(Z)\ge \mathbb E_{\rm order}G+
c\,[sD(1)-D(\beta)-A'-B-C]_+.\tag{5}
\]
For unequal means substitute \(\sum_i s_i\big(h(s_i)-\mathbb E h(y_i)\big)\) for \(sD(1)\).

**Proof.** Sample \(X\) in priority order by fresh independent uniforms \(U_i\) using \(X_i=1_{U_i\le x_i}\). The set \(V=\{i:U_i\le b_0(t_i)\}\) has the exact law of \(T_\beta\), since the pairs \((U_i,t_i)\) are independent across sites. It may depend on \(M\). Pointwise
\[
D(M)\le D(V)+\sum_{i\in M\setminus V}h(s_i).
\]
Given prior draws and priorities, the conditional probability of an excess inclusion at \(i\) is \((x_i-b_0(t_i))_+\). Therefore \(\mathbb E D(M)\le D(\beta)+C\). Expand (2) in terms of deficits, use (3), and average over orders. The positive part is convex. No assumption of independent coordinates within an input is made.

All terms in (5) can be computed from ordinary one-step distributions and their positions, with
\[
D(t)=\sum_i\mathbb E\big[1_{t_i\le t}\{h(s_i)-h(x_i)\}\big].
\tag{6}
\]
This follows by expanding the entropy on the subset of sites with priority at most \(t\). Only the threshold average \(\beta\) enters \(D(\beta)\), so one may optimize the profile of the threshold without changing this argument.

## 4. Application to the union-closed conjecture

For a uniform member of a union-closed family use **absence** indicators, making union coordinatewise intersection. Read any block of \(n\) coordinates first, with random internal priorities, then the remaining coordinates in a fixed order. Apply (5) to that block and the ordinary independent-input bound to the remaining sites. Closure gives \(H(Z_{\rm all})\le H(X_{\rm all})\). Consequently the sum of the independent-input surpluses and the correction in (5) is nonpositive. This constraint is available even when the marginal on the first block is far from uniform.

As a test, take the 24-stage model in Section 7.1 of [Astronage, 4 December 2026](https://hexagonmath.org/2612.00374v1). Here \(s=1-0.3852\), \(b=0.68842\), \(q_j=s+j(b-s)/23\), \(j=0,\dots,23\). Start with \(d_{23}=1\) and work backwards using
\[
d_j=\frac{(q_{j+1}-q_j)q_j}{\log2-h(q_j)}
\sum_{k>j}\frac{d_k\log 2}{q_k^2}.
\]
Normalize the \(d_j\) to sum to one. In the successive intervals of durations \(d_j\), write \(q(t)=q_j\). The forecast is \(q(t)\) with probability \(s/q(t)\), and zero otherwise. The independent comparison uses two independent draws of this law. This is a proposed limiting profile, with no family presumed to realize it.

For this profile the input and independent output densities at time \(t\) are \(s h(q(t))/q(t)\) and \(s^2 h(q(t)^2)/q(t)^2\). With \(a=s\), \(b_0(t)=q(t)\), the three errors in (5) vanish. Evaluating (6), the surplus **per high site** is bounded below by
\[
\int_0^1\left[\frac{s^2h(q(t)^2)}{q(t)^2}-\frac{s h(q(t))}{q(t)}\right]dt
+\frac{1-b}{1-sb}\left[s d(1)-d\left(\int_0^1q(t)dt\right)\right],
\tag{7}
\]
where \(d(t)=D(t)/n=t h(s)-\int_0^t s h(q(u))/q(u)\,du\).

The rational enclosure in [certificate.py](certificate.py) gives the following results in nats.

| Quantity | Approximate value |
|---|---:|
| Original independent surplus | −0.00305733576 |
| Net surplus from the constant choice \(a=0,b_0=b\) | +0.00126094367 |
| Net surplus from \(a=0,b_0=q\) | +0.00207258706 |
| Net surplus from (7) | +0.00583705410 |

In that model, the middle type has rate \(r=.803\); its independent output-to-input ratio is \(s h(r^2)/(r h(r))>1\), and the low type has limiting ratio \(2s>1\). Thus neither type pays for the positive surplus (7). More generally, no sequence of actual families can have these limiting input and independent-pair profiles with an asymptotically nonnegative independent surplus on the other sites. To be precise, assume common high-site means tending to \(s\), convergence in law of \((t_i,x_i,y_i)\) for a uniformly chosen high site to the indicated priority and independent pair conditional on it, and a lower limit of at least zero for the outside surplus divided by \(n\). Equations (4)–(6) pass to the limit because all integrands are bounded and continuous except at finitely many priorities of measure zero. This contradicts closure.

The same calculation, changing only \(p=1-s\) and regenerating the durations, rules out the analogous model at \(p=.39\) with net surplus greater than \(0.00104\), subject to the same outside-surplus hypothesis. This numerical statement addresses that profile only.

## 5. Limits and next tests

The correction vanishes on independent input bits. A proof approaching frequency one half therefore requires additional experiments, for example correlated inputs. Integrating (5) with the common-prefix and resampling constraints of [Yang and Zhang, 10 December 2026](https://hexagonmath.org/2612.01098v1), whose preprint claims 0.38880, remains open in this note. No reliance on their computational proof is needed here. Earlier comparisons include [Gilmer](https://arxiv.org/abs/2211.09055), [Peng](https://hexagonmath.org/2612.00255v1), and [Chen and Zhang](https://hexagonmath.org/2612.00758v1). The profile tested above is from an earlier relaxation and its exclusion does not establish priority over other methods.

## 6. Stronger comparison by an information chain

There is a simpler second bound which is more effective in the numerical example. Independence of \(X,Y\) is needed, but they can have different laws, and one may choose the reading order of \(X\) adaptively. Write \(r_i=\Pr(Y_i=1)\), and now let \(D_Y(S)\) denote total correlation of \(Y_S\). A deterministic reading strategy queries one previously unqueried coordinate at each step as a function only of past answers, until all bits are known. Write \(I_k\) for its next index and \(p_k\) for the posterior chance of a one at that index given the history.

**Theorem 3.** For every such strategy,
\[
H(X\cap Y)\ \ge\
\sum_{k=1}^n\mathbb E h(r_{I_k}p_k)-
\mathbb E D_Y(M).
\tag{8}
\]
If a separate priority sampling procedure for \(X\) uses the thresholds of Theorem 2, then
\[
\mathbb E D_Y(M)
\le D_Y(\beta)+\sum_i I(Y_i;Y_{[n]\setminus\{i\}})\mathbb E(x_i-b_0(t_i))_+ .
\tag{9}
\]
Here \(D_Y(\beta)=\mathbb E D_Y(T_\beta)\), and \(x_i\) in (9) is the forecast for generating the mask in priority order. It can use a different order from (8).

**Proof.** Identify \(Z=X\cap Y\) with its bit vector. We have
\[
H(Z\mid X)=\mathbb E H_M=\sum_i s_i h(r_i)-\mathbb E D_Y(M).
\]
The sequence of answers determines \(X\) and conversely. Apply the mutual-information chain rule to this sequence and \(Z\). Conditional on a particular history, \(I_k=i\) is fixed. By discarding the other output bits we lower-bound this conditional contribution by
\[
I(X_i;Z_i\mid \text{history})=h(r_i p_k)-p_k h(r_i).
\]
This equality uses independence of \(Y\) and the entire query process for \(X\). Since each index is queried exactly once, the total negative term after averaging is \(\sum_i s_i h(r_i)\). Adding the conditional entropy proves (8). Equation (9) is the same coupling as in Theorem 2, with the improved cost for adding coordinate \(i\), namely its mutual information with all other coordinates. The cost bounds every increment by data processing.

For regular \(X,Y\) of the same law, a particularly simple necessary test on a first block with nonnegative outside surplus is therefore
\[
\frac{1}{n}\sum_i \mathbb E\big[h(sx_i)-h(x_i)\big]
\le \frac{1}{n}\left[D(\beta)+\sum_i I(X_i;X_{-i})\mathbb E(x_i-b_0(t_i))_+\right].
\tag{10}
\]
For any desired threshold profile one can replace each mutual information by \(h(s)\). The function \(x\mapsto h(sx)-h(x)\) is convex, with second derivative \((1-s)/((1-x)(1-sx))\) on the open interval. Equation (10) depends only on the **one-copy** forecast laws when the simple cost is used. It no longer requires joint convergence for the pair of independent forecasts.

For the same limiting two-point models with \(b_0(t)=q(t)\), (10) says that
\[
\int_0^1 \frac{s}{q(t)}[h(sq(t))-h(q(t))]dt-d(\beta)\le0.
\tag{11}
\]
The left side is strictly greater than 0.0081516 at \(p=.3852\), 0.0038219 at \(p=.39\), and 0.0019048 at \(p=.392\), using the same construction of durations in each case. In particular the specified model remains impossible even allowing an outside loss strictly smaller in absolute value than those margins per high site. At \(p=.395\) this particular test gives a negative value. None of these tests covers arbitrary forecast laws.

### Reproduction

Run `python3 certificate.py 0.3852 0.39 0.392 0.395`. The only transcendental calculation is the power series for \(\log x=2\operatorname{atanh}((x-1)/(x+1))\); its tail is bounded by a geometric series, with directed integer rounding at all steps. Run `python3 test_entropy.py` on Python 3.10 or later for a separate floating-point audit on arbitrary finite laws. This audit checks the inequalities by enumerating possible histories and measuring the exact discrete distributions up to floating-point rounding. Neither the finite audit nor the profile calculations are used as a substitute for the proofs.

## 7. A multiplicative inequality for the maximum-entropy curve

Let \(\mathcal G\) be any intersection-closed family of subsets of \([n]\) containing both the empty and full sets. Put
\[
F(s)=\max\{H(X):X\in\mathcal G\text{ almost surely},\ \Pr(X_i=1)=s\ \forall i\},\qquad
\Lambda(s)=n h(s)-F(s).
\]
All rates are attainable by mixing the two extremal sets. The maximum exists by compactness. For \(0<s,t<1\) define
\[
\kappa(s,t)=\frac{\log(1-st)}{\log(1-s)}.
\]
Then
\[
\Lambda(st)\le \kappa(s,t)\Lambda(s)+s\Lambda(t).
\tag{12}
\]
One may interchange \(s,t\) and take the smaller bound. If \(\Lambda(s)>0\) the displayed inequality is strict.

Indeed, let \(X,Y\) be independent entropy maximizers at \(s,t\). Their intersection is feasible at \(st\). The term \(\mathbb E D_Y(M)\) in (8) is at most \(s\Lambda(t)\) by (2), which also holds for different input laws. More directly expand \(D_Y(M)\) in a fixed reading order and replace each earlier masked set by its full past. The mean presence of each index in the mask is \(s\). For the remaining term use the binary relative entropy inequality
\[
D_{\rm KL}(t u\Vert t s)\le\kappa(s,t)D_{\rm KL}(u\Vert s),\qquad 0\le u\le1.
\tag{13}
\]
Here the arguments denote Bernoulli parameters. To see this, both divergences as functions of \(u\) vanish with their first derivatives at \(s\), and their second derivatives have strictly decreasing ratio \(t(1-u)/(1-tu)\). Thus their ratio for \(u<s\) is largest at \(u=0\). Explicitly, their ratio is a weighted average of the second-derivative ratio over \((u,s)\) with density proportional to \((v-u)/(v(1-v))\). Increasing \(u\) shifts this density to the right in likelihood-ratio order, since \((v-u_2)/(v-u_1)\) increases in \(v\) for \(u_1<u_2\). For \(u>s\) the ratio is at most the second-derivative ratio at \(s\), strictly below the average at \(u=0\). The value at zero gives (13).

Sum (13) over the input forecasts \(u=x_i\) in a fixed order and take expectations. The corresponding means are \(s\) and \(ts\), respectively, so the right side sums to \(\kappa(s,t)\Lambda(s)\). If the forecasts are not all constant, at least one exceeds \(s\) with positive probability, giving strict inequality. Combining this with (8) proves (12). This contraction argument is included to give a usable consequence of the mask formula, without asserting that the scalar contraction or (12) is itself new.

### Where the exact conjecture still enters

In a regular uniform family with common absence frequency \(s>1/2\), the entropy maximum occurs at \(s\). For any \(t\) with \(h(st)>h(s)\), (12) therefore forces
\[
s\Lambda(t)\ge n[h(st)-h(s)]+[1-\kappa(s,t)]\Lambda(s).
\tag{14}
\]
The crucial missing step is an **upper** bound for \(\Lambda(t)\) near \(t=1\) under the additional assumption of regularity of the uniform law. Intersection closure alone allows very sparse sets near the full set, so assuming a small value there would be unjustified. Equation (14) is a necessary condition, not a contradiction.
