# A weighted stability deduction for the union-closed conjecture

Research draft, 13 December 2026. All logarithms are natural. This draft gives a **conditional extension of a recent computer-assisted preprint**. It is not a proof of the half-frequency conjecture. It relies on local analytic and numerical inequalities from [Yaoran Yang and Yutong Zhang, *A frequency bound of 0.3888 for union-closed families*, 10 December 2026, version 1](https://hexagonmath.org/2612.01098v1), abbreviated YZ. I have not independently replayed their complete calculation. The exact external inputs are stated below. This distinction matters, since a uniform frequency theorem by itself would not imply the stability estimate.

## Result and novelty target

Put \(c=0.3888\) and \(g=0.0000022\). For a finite union-closed family \(\mathcal F\) and an arbitrary probability law \(P\) on that family with all occurrence probabilities at most \(c\), the target inequality is
\[
 (1+g)H(P)\le \log|\mathcal F|. \tag{S}
\]
Subject to the local inputs below we prove (S). Hence for uniform sampling from any nontrivial such family the largest frequency satisfies
\[
 p_{\max}\ge c(1+g)=0.38880085536>0.38880085. \tag{U}
\]
No general constant of 0.39 or larger follows from the argument.

The main change is to compare the **full cross entropies of four output laws** with the input entropy, leaving a nonzero budget for nonuniform input. A second comparison controls the entropy outside the retained set. A product and smoothing argument then removes the maximum-surprisal assumption. In particular this approach controls arbitrary laws, in contrast with a finite-size strict bound on the uniform law.

## 1. The input experiment and the external inequalities

Start with a strictly positive input law \(P\) on \(\mathcal F\) with all occurrence probabilities at most \(c\). Discard unused ground points. Write \(H=H(P)\) and
\[
 d_* = \max_{x\in\mathcal F}[-\log P(x)]-H\ge0.
\]
The case \(H=0\) is automatic. We use YZ's notation in this section, with **presence** input words and omission probabilities \(m_i\ge s=0.6112\). Replace each input draw by a sample from \(P\), including draws conditional on any prescribed record. Each observation or resampling test uses the true probabilities for that law.

Use the deletion order of YZ Definition 3.2 with the final feature test exhausted. If needed, subdivide the entropy pass by exhausting the threshold 0.09 before 0.295. Give sites removed initially for nonmaximal incidence the class of their actual entropy at removal. These entropies are at most \(c\log 2<.295\) by containment. Denote the retained block by \(V\), its size by \(n\), and read the exterior \(E\) in reverse deletion order. Use independent priorities on \(V\). Let \(e_i\) and \(u_i\) be the input entropy and the supplied-history independent-union entropy at that read, as in YZ Section 3.2. The classes in the exterior are

* \(E_1\) with \(e_i\le.09\),
* \(E_2\) with \(.09<e_i\le.295\),
* \(E_F\) with \(.295<e_i\le.350\) removed by the feature test.

The subscript \(l\) means \(m_i<.61230\), and \(h\) means the complementary range. All statements use the input law, with no size assumption. Put \(H_V=H(X_V)\), \(H_E=\sum_E e_i=H-H_V\) and \(L_E=\sum_Eu_i\).

We need the following local inequalities from [YZ, Sections 7–8 and Appendix B](https://hexagonmath.org/pdf/2612.01098v1). Their use here means using the indicated **inequalities on the forecast laws**, including the directed numerical comparisons, not the conclusion of their main theorem.

**High input (H).** Use the public-record pairing of YZ Definition 6.1, and all constants at \(T=9.55\), including \(\epsilon_A=.000072\) and \(d=.00145\). For each retained site the paired expression \(P_i^{\rm pair}\) of YZ Section 6.3 is nonnegative. The constraints needed on the high law are \(m_i\ge s\), the entropy floor and feature test (3.1), the two independent histories, the actual coarsening by count histories, the two forecasts with nested predecessor sets, common-cell conditional independence, and the pooled count channel. This is the local assertion of their Estimates 2 and 3. All these constraints hold for the weighted sample. In detail, each early posterior is a conditional expectation of its refinement, the coarsened count probabilities are averages of the independent product probabilities, and the pooled channel on a split count has probability \(2^{-j}\) of omission by exchange of the two arms. None of these facts requires equiprobability of input words. The feature bound follows by convexity and the entropy floor by conditional entropy monotonicity. For the stopped-step reference the conditional probabilities of the copied bits are the actual ones under \(P\), exactly as in YZ Lemma 8.11.

**Exterior input (E).** Use the sitewise comparisons in YZ Proposition B.3(ii), formula (B.5), Steps 2–5, and the endpoint and mark comparisons used there. With conditional cross entropies replacing the fibre sizes as specified below, the paid exterior expression is at least
\[
 .0000040593|E_{2,l}|+.00001237|E_{F,l}|
 +.00397453\sum_{E_{2,h}\cup E_{F,h}} P_i^+ . \tag{E}
\]
Here \(P_i^+\) is the optimized gate lower bound in their Appendix B.2. We dropped nonnegative terms and replaced .00480046 by .00397453. We also use the pointwise bound \(D_i:=2m_i e_i-u_i\le.216 P_i^+\) in these two high-mean classes (Step 5 uses .21576 and .215668, respectively). In applications with every \(m_i=s\) the high-mean classes are empty.

The important issue for (E) is that its numerical hypotheses refer to single-site forecast means, entropy moments, and one feature test. The scalar planes in (B.7) are valid on the entire tested moment boxes. The omitted-pool mark calculation conditions on histories of independent returns from the common receipt. With weighted input, the conditional joint distribution of the two bits of any one return given its own histories is still the product of the two original forecasts, and the returns are still independent given the full receipt. The future-information identity \(\sum_i\nu_i=\lambda-\iota\) is a mutual-information chain rule. These facts supply the same price and endpoint calculations. For sites removed at the start, YZ Proposition B.4 explains the transfer of these sitewise comparisons to the maximal-incidence-first order. Only the comparisons before the additional dominated-site reassembly are required here.

These local transfers are the part a referee should verify against the preprint and [its source records](https://hexagonmath.org/src/2612.01098v1/files). They are stated explicitly as inputs so that the new deduction can be checked separately from that substantial external dependency.

## 2. Four cross-entropy surpluses

Let \(Z=X\cup Y\) for two independent samples. Let \(W\) be the common-trace union of YZ Section 4.2, with the exterior extension chosen for their gate estimates. For \(j=2,3\), draw \(j\) independent returns of the input pair given \((K,Z_E)\), where \(K=X_V+Y_V\) is the vector of counts. Let \(T_j\) be the union of the first arm from every return, so \((T_j)_V=U_j\) in YZ. Each output is supported on \(\mathcal F\).

For any of these full output words \(O\), define
\[
 S(O)=\mathbb E[-\log P(O)]-H,\qquad
 C(O)=\mathbb E[-\log P(O_E\mid O_V)].
\]
Every \(S(O)\le d_*\). With \(B=257363/27800\), \(L=2.12392\), \(w_2=.03\) and \(w_3=.97\), consider
\[
 \mathcal S=B S(Z)+L S(W)+\sum_{j=2,3} w_j S(T_j)
 \le (B+L+1)d_* .\tag{1}
\]

For clarity the following expansions use precisely the high quantities of YZ Section 5 and the priority averages there. Let \(P_V\) be the high input law, \(G=Z_V\), and write \(\Xi_E=C(Z)-H(Z_E\mid G)\), a nonnegative conditional divergence. Define \(\lambda=H(Z_E\mid K)-L_E\), \(I_0=I(K;Z_E\mid G)\), all as in YZ with the indicated changes. By the cross-entropy chain rule,
\[
\begin{aligned}
 S(Z)&=\sum_V(u_i-e_i+g_i+R_i)+L_E-H_E+\lambda+I_0+\Xi_E,\\
 S(W)&=\sum_{M_i=0}(u_i^C-e_i+g_i^W)
  + I(W_V;M)+D(\mathcal L(W_V)\Vert P_V)+C(W)-H_E,\\
 S(T_j)&=\sum_V[h(m_i^2+2a_jm_i(1-m_i))-e_i-D_{j,i}+P_{j,i}]
  -\operatorname{TC}(U_j\mid K)+C(T_j)-H_E .
\end{aligned}\tag{2}
\]
The first line follows by conditioning the high cross entropy on the preceding counts. The second expands the high output entropy conditional on the copy mask. On the last line interleave a pool bit and a count bit in that order. The marginal of a pool bit conditional on the entire count vector depends only on the count at that site, which gives the conditional total-correlation term. These are identities of finite probability distributions.

For the exterior chain, \(C(W)\ge H(W_E\mid W_V)\) suffices for the common gate. For each opposing pool the expected exterior cross entropy is the sum, over exterior sites, of the next-bit entropy given all returned prefixes plus the relative entropy to the input transition evaluated at that pool's prefix. This follows by expanding the product of the conditional input probabilities on the output path. Thus \(C(T_j)\) replaces YZ's expected log fibre size exactly in Appendix B.1 (see also the proof passage in source record 197e50a5e76a59c0 after (6)). The two opposing pools have equal expected cross entropies by arm symmetry. No count of equiprobable suffixes is used. In particular the calculation of \(J_{\rm pre},J_{\rm or},D_{\rm bit}\) in that record and the algebra of Proposition B.1, Step 2 are unchanged.

Substitute (2) into (1). The high-site sum and the pairing are exactly those in YZ (5.1), (6.1), (6.2), since no constant log fibre size occurs there. For the exterior the expression is
\[
 B(L_E-H_E+\lambda+I_0+\Xi_E)
 +L(C(W)-H_E)+\sum_jw_j\{C(T_j)-H_E+K_j\},
\]
where \(K_j=A_j(2\operatorname{TC}(X_V)-\operatorname{TC}(K))-\operatorname{TC}(U_j\mid K)\) is their orientation term. To check equality with the expression paid in YZ Section 5.4, use \(D_E=A_E+Q_E\) and \(A_E=(1+\gamma)H_E-L_E\); the coefficients of \(L_E,H_E\) become \(B,-(B+L+1)\), respectively. Consequently (H), (E), and \(C_0-\theta\epsilon_A-rd>.0000364\) imply
\[
 (B+L+1)d_*\ge .0000364 n+.0000040593|E_{2,l}|
 +.00001237|E_{F,l}|+.00397453\sum_{E_{2,h}\cup E_{F,h}}P_i^+ .
 \tag{3}
\]
We use (3) for \(n>0\) only.

## 3. Controlling the remaining entropy

Independently \(d_*\ge H(Z)-H\ge\sum_i(u_i-e_i)\). The ordinary independent-union entropy estimate gives \(u_i\ge(\sqrt5+1)m_i e_i/2\) (e.g. [Sawin](https://arxiv.org/abs/2211.11504)). Thus the loss on \(V\) is at most \(.0111 H_V\). On the three exterior tiers we have
\[
 u_i-e_i\ge\begin{cases}
 .046 e_i&i\in E_1,\\
 .00559 e_i&i\in E_2,\\
 .00005 e_i&i\in E_F.
 \end{cases}\tag{4}
\]
Indeed, for positive entropy let \(q\) solve \(h(q)/q=e_i/m_i\). The product fit of YZ Lemma 3.4 gives \(u_i/e_i\ge m_i h(q^2)/(q h(q))\), with this ratio increasing in \(q\ge .8\). The respective lower bounds for \(q\) are .967, .8555 and .82. A zero entropy needs no estimate. If \(V\) is empty, (4) alone suffices.

Add .00244 times this independent comparison to (3). The coefficient of each unit of input entropy on the right is strictly greater than \(.0000022(B+L+1+.00244)\). For \(V\) use \(H_V\le .669n\); on \(E_{2,l}\) and \(E_{F,l}\) use their entropy ceilings. On either high-mean tier use the gate term if \(P_i^+\ge e_i/2\), otherwise \(u_i-e_i\ge(2s-1-.216/2)e_i\). All new scalar comparisons are reproduced in [stability_numbers.py](stability_numbers.py). Hence
\[
 d_*\ge g H.\tag{5}
\]

## 4. Tensor smoothing and dilution

Let \(P\) be arbitrary, of possibly smaller support. Put \(N=|\mathcal F|\). On the disjoint union of \(k\) copies, form the product family and adjoin the empty member if necessary, obtaining a union-closed family of size at most \(N^k+1\). Let \(U_k\) be its uniform law. With \(a_k=1/k\), take
\[
 P_k=(1-a_k)P^{\otimes k}+a_k c U_k + a_k(1-c)\delta_{\varnothing}.
\]
Every coordinate has frequency at most \(c\), and every atom has probability at least \(a_k c/(N^k+1)\). Concavity of entropy gives \(H(P_k)\ge(1-a_k) kH(P)\). Apply (5), divide by \(k\) and pass to the limit to get (S).

For uniform sampling with maximum frequency \(p>0\), take instead a mixture of \(k\) independent uniform rows with weight \(\alpha=\min(1,c/p)\) and the empty member with weight \(1-\alpha\). Each frequency is at most \(c\), so (S) gives \((1+g)\alpha k\log N\le \log(N^k+1)\). For \(N\ge2\), let \(k\to\infty\) to obtain \(p\ge c(1+g)\). The single nonempty member case is immediate.
