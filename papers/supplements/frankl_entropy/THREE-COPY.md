# Entropy growth for three coupled copies of a Boolean vector

**Main research draft, 13 December 2026.** This is a proposed generalization of [Yang and Zhang, *A frequency bound of 0.3888 for union-closed families*, 10 December 2026, v1](https://hexagonmath.org/2612.01098v1). The proof depends on their computer-assisted **local inequalities** as identified in Section 3 below. I have not independently replayed their entire numerical package. The new deduction, its separate numerical certificate, and its scope are specified here for verification. It does not settle Frankl's conjecture.

Let \(P\) be any probability law on subsets of a finite set and let
\[
 p=\max_i P(i\in X),\qquad
 M_j(P)=\max H(X_1\cup\dots\cup X_j),
\]
where all \(j\) marginals are \(P\), with arbitrary dependence. The maximum exists by compactness. Put \(M_*(P)\) equal to the maximum over **either two or three conditionally i.i.d. copies**. This means a random law of barycenter \(P\) is sampled first, and then two or three independent samples are taken from that law; the arity is fixed for the experiment. This maximum exists as well, by compactness of the convex hull of the pairs (law, i.i.d. output law). We have \(M_3\ge M_*\), since an arbitrary coupling of three copies can simply duplicate one of two arms.

The strongest form is in Sections 6–8 below. Earlier support-relative entropy stability estimates at caps up through .387 appear in [YZ ancillary source record 49513909d03f78eb](https://hexagonmath.org/api/v1/works/2612.01098v1/source?path=anc%2Fproof%2Frecords-4-7.json). Here the target is the entropy of a union of a fixed number of copies.

## 1. Proposed theorem

Subject to the local inputs in Section 3, for \(p>0\),
\[
 \boxed{M_3(P)\ \ge\ (1+g)\min\{1,c/p\}H(P),\quad
 c=.3888,\quad g=.00000283.} \tag{1}
\]
At \(p\le c\), the stronger conclusion \(M_*(P)\ge(1+g)H(P)\) also holds. The input support need not be closed under any operation. For \(p=0\) both entropies vanish.

In particular there is a dimension-independent multiplicative entropy gain whenever \(0<p<c(1+g)=.388801100304\) and \(H(P)>0\). Applied to the uniform law on a family closed under pairwise unions, the output support is contained in the original family. This recovers the candidate frequency bound. Applied to a uniform law on any nonempty family \(\mathcal A\) with \(p\le c\), it gives
\[
 |\{A\cup B\cup C:A,B,C\in\mathcal A\}|\ge|\mathcal A|^{1+g}.
\]
Repeated sets are allowed in this expression. The fixed-arity entropy conclusion contains more information than a lower bound on the full union closure. The two-copy conclusion with this same factor does not follow from the proof.

## 2. Why an entropy comparison is possible

The source preprint uses the uniform input law as the reference law in cross entropies for four outputs. The observation here is that the proof of the local lower estimates does not require a **common** reference law. For each experiment take its **own output law** as reference. This converts the comparison into a statement purely about entropy. The nonuniform input and its output may even have disjoint support on some words. The statement about the choice of reference is justified by the calculations below.

First suppose all input frequencies are exactly \(c\). Identify repeated columns and ignore unused sites. Let \(H=H(P)\). Use the deletion procedure, class names and constants of [STABILITY.md, Section 1](STABILITY.md). Since all marginals agree and the columns are distinct, no proper incidence containment occurs. The deletion can start directly with the entropy passes .09, .295 and the additional feature test. Set \(s=.6112\), \(\gamma=2s-1\). All words and histories below are sampled with their actual probabilities.

The four outputs of the source experiment are as follows.

1. \(Z=X\cup Y\) with independent inputs.
2. \(W\) uses the shared mask on the retained sites, independent completions there, and the optimized exterior gates of YZ Appendix B.2. The conditional law of each arm is its true one-arm law. This is conditionally i.i.d. given the common trace, the public choices and the shared gate coins. Indeed the calibrated gate has joint omission probability \(xy+v_t(x)v_t(y)\); a fresh shared fair sign \(\epsilon\) allows the arms to use conditional rates \(x+\epsilon v_t(x)\), \(y+\epsilon v_t(y)\) with independent private randomness. The gate choices depend on the common trace and public data, and \(0\le v_t(x)\le\min(x,1-x)\). See source records b50f6efc2efe1bd8 and 57c347e0d7243c88.
3. For \(j=2,3\), let \(K=X_V+Y_V\) be the high-site presence counts. Conditional on \((K,Z_E)\), resample \(j\) independent ordered pairs with that conditional law. Take the union \(T_j\) of the first arm of each return. The arms in this union are conditionally i.i.d. and each has law \(P\). Write \(U_j=(T_j)_V\).

Set \(S(O)=H(O)-H\), \(C(O)=H(O_E\mid O_V)\) for each experiment. Let \(B=257363/27800\), \(L=2.12392\), \(w_2=.03,w_3=.97\). The comparison needed here is
\[
 B S(Z)+L S(W)+\sum_jw_j S(T_j)
 \ge .0000364 n+.0000040593 |E_2|+.00001237|E_F|. \tag{2}
\]
Here \(n=|V|>0\); the empty-retained case is handled separately. In particular (2) is a lower bound and **no** upper bound from union closure enters it.

## 3. Local inputs and the change of reference

We specify the parts of [the YZ paper](https://hexagonmath.org/pdf/2612.01098v1) and [its ancillary records](https://hexagonmath.org/src/2612.01098v1/files) needed for (2). The scalar calculations of YZ are substantial and are external inputs to this note. The statements labelled (H) and (E) in [STABILITY.md](STABILITY.md) are used only at common omission mean \(s\). We detail the role of the references so the reduction can be checked at the level of the local estimates.

**Independent high word.** In the expansion of \(H(G)\) for \(G=Z_V\), take
\[
 R_i=H(G_i\mid G_{<i})-H(G_i\mid K_{<i})\ge0 .
\]
This is the mean divergence from the count-history posterior to the ordinary output posterior. It is nonnegative since the earlier counts determine the earlier union. Then \(H(G)=\sum_V(u_i+g_i+R_i)\) with the original \(g_i=H(G_i\mid K_{<i})-u_i\). Also \(H(Z_E\mid G)=L_E+\lambda+I_0\), with \(\Xi_E=0\).

**Pooled high word.** The conditional channel at a site given \(K\) is still the omission channel \(1,2^{-j},0\), because exchanging the arms leaves the receipt unchanged. In the pool expansion (2) of [STABILITY.md](STABILITY.md) use the receiver
\[
 P_{j,i}=I(U_{j,i};K_{<i}\mid U_{j,<i})
 + I(K_i; U_{j,<i}\mid K_{<i},U_{j,i}).
\]
This identity follows by interleaving the pool and count bits. The first summand replaces the divergence to the input-word reference, and both terms are nonnegative.

**Shared-mask high word.** In YZ Section 6.2 replace the reference high law by \(\mathcal L(W_V)\). Explicitly the reference on word and mask, with the exposed priorities held fixed, is
\[
 \mathcal L(W_V)(w)\prod_i P(M_i=b_i\mid W_i=w_i,M_{J_i}=b_{J_i}).
\]
The product telescopes to a probability in the reverse exposure order for each word. Its divergence from the actual joint experiment, with the actual law in the first argument, has no marginal divergence term. The same mutual-information and rank decomposition of YZ Lemma 6.2 applies. The high output law is independent of the auxiliary priorities since the common high experiment uses only the mask, followed by independent conditional draws. The late conditional divergences are nonnegative. In the stopped-step comparison of YZ Lemmas 8.11–8.13 the prior omission probability \(\xi\) of the reference is now computed from the new law. The scalar estimate in Lemma 8.13 is explicitly uniform over **every** \(\xi\in[0,1]\). Thus the stopped-step lower bound survives the replacement. Only words of positive probability are evaluated.

**High local numerical input (H).** Use the pointwise forecast comparisons of YZ Estimates 2–3. The early estimate uses the preceding stopped-step bound. In the late estimates the count-history posterior, its information gain \(g_i\), the common-cell posterior and the fitted rate are unchanged by choice of reference. The receiver terms occur as nonnegative terms: see in particular (B.18), (B.37), (B.48), and Proposition B.27. The versions involving an extra maximum with a global inequality are unnecessary. The forecast laws are finite; conditional on any common cell the two high completions are independent. The entropy floor and feature test (3.1) hold by conditional Jensen for the actual input law. These are the local hypotheses being used, with the nonnegative receivers given above. The estimates do not require an output to be a word of positive **input** probability.

**Exterior local numerical input (E).** In the pooled comparison the expected exterior log fibre size is replaced by \(C(T_j)\). Its chain expansion is exactly the sum of the full-prefix, all-returns bit entropies and their divergences to the actual pooled-word transition. Indeed the high pool and the earlier pooled exterior are functions of the supplied return prefixes. This gives the identical decomposition of YZ Appendix B.1 and record 197e50a5e76a59c0 after (6), with a nonnegative divergence term. The orientation, endpoint and omitted-pool estimates use the *input pair* product law given a single return's own histories and the refinement by all returns' histories, not the pooled-word receiver. See record 9fbf034490260c4d, equation (3), and the mark calculation in YZ Proposition B.3. The common extension requires only a lower bound on \(H(W_E\mid W_V)\) from conditioning on the two previous arms, valid for the actual transition laws. Thus the numerical planes and prices in Proposition B.3(ii), formula (B.5), give the two stated exterior count coefficients. No high-mean tier is needed.

**Assembly.** The three expansions in (2) of [STABILITY.md](STABILITY.md) now hold with \(S,C\) as defined here, \(\Xi_E=0\), \(D(\mathcal L(W_V)\Vert\mathcal L(W_V))=0\), and the displayed nonnegative receivers. The linear collection into the orientation term and the high-site scores is identical to that in the companion note. Pairing the priorities as in YZ Section 6 produces the constant \(C_0-\theta\epsilon_A-rd>.0000364\). Applying (H) and (E) proves (2). This argument uses neither the number of input words nor a common law for the four output experiments.

## 4. From (2) to three copies

For the same inputs the supplemental comparison in [SHIFT.md, Sections 2–4](SHIFT.md) is directly an entropy comparison. With \(\ell=.1\),
\[
 (1+\ell)S(Z)+\gamma S(W)\ge -.0039 n+.022 H_1+.00695 H_2+.0065 H_F.
\]
Its [separate rational certificate](shifted_certificate.py) verifies the new numerical part. Add .0032 times this inequality to (2). Since the coefficients of the four surpluses are positive, the calculation of [SHIFT.md, Section 5](SHIFT.md) forces at least one output to have entropy at least \((1+g)H\). When \(V\) is empty, the independent output alone gains at least .00005 times the input entropy by the product fit. This proves the conditionally i.i.d. assertion for equal marginals.

**Unequal marginals below the cap.** There is a shorter marker transfer here than in the stability argument. For \(k\) independent input rows, duplicate each column. At each original site \(i\) choose one common marker pair for every row, with probabilities \(b_i,b_i,1-2b_i\) on \(10,01,00\), where \(b_i=(c-p_i)/(1-p_i)\). Take the OR of each duplicate with its designated marker. Each frequency is now \(c\). Taking the AND of each duplicate pair recovers the original rows, so the marked law has entropy at least \(kH(P)\).

Apply the equal-frequency result and then decode each input arm. The decoded rows retain the original law and the conditional i.i.d. property. The entire marked output can be computed from the \(k\) rowwise decoded unions and the merged marker bits. For this argument lift each sampled arm back to a generating row-and-marker pair by its conditional law, independently given the sampled arms. Thus its entropy is at most \(k M_*(P)+2n_0\log2\), with \(n_0\) the number of original coordinates. Letting \(k\to\infty\) gives the asserted bound on \(M_*\).

**Removing the cap.** For \(p>c\) put \(a=c/p\), and apply the result to
\[
 Q_k=aP^{\otimes k}+(1-a)\delta_{\varnothing}.
\]
Its entropy is at least \(akH(P)\). For any coupling of three arms with this law, reveal the three mixture indicators by lifting each arm independently through its conditional distribution. For a particular indicator pattern \(b\) of probability \(w_b>0\), the relative entropy to \(P^{\otimes k}\) of any active arm conditioned on that pattern is at most \(\log(1/w_b)\), by the pointwise density bound. The sum of the relative entropies of its individual row marginals to \(P\) is at most that same quantity. Pinsker's inequality and Cauchy–Schwarz imply that the sum over rows of the total variation errors is at most \(\sqrt{k\log(1/w_b)/2}\).

For each row, replace the active marginals by exactly \(P\) via individual maximal couplings. The probability of changing the union is at most the sum of the marginal errors. If at least one arm is active, duplicating it fills missing slots, so the entropy after this repair is at most \(M_3(P)\). With no active arm the original entropy is zero. The average repair probability, over rows and patterns, is at most \(3\sqrt{3\log2/(2k)}\) since the indicators have entropy at most \(3\log2\). By the finite-alphabet entropy continuity bound and Jensen, the average entropy error tends to zero. Subadditivity on rows, then discarding the indicator record at cost at most \(3\log2\), gives
\[
 M_3(Q_k)\le k M_3(P)+o(k).
\]
Combining with the lower bound \((1+g)akH(P)\) proves (1).

## 5. Scope and a remaining gap

This establishes the stated implication from the local comparisons. A fully independent audit would need to reproduce those comparisons, including the finite numerical verifications in the external preprint. The argument gives a conditionally i.i.d. experiment of arity two **or** three under the cap and an unrestricted three-copy experiment in (1). It does not deduce a two-copy gain at this threshold, does not establish the general half-frequency bound, and makes no claim of priority. Compare the two-copy question of [Sawin](https://arxiv.org/abs/2211.11504) and its qualitative relation to the union-closed problem in [Peng](https://hexagonmath.org/2612.00255v1).

## 6. Strengthening by revealing the activity flags

The argument of this section improves (1) near the cap and preserves conditional independence, by adding a sublinear number of independent test coordinates to the tensor power. Let \(C_j(P)\) now denote the largest union entropy of **exactly** \(j\) conditionally i.i.d. arms of marginal \(P\), and put \(I(P)=H(X\cup Y)\) for independent copies. Thus \(M_*=\max(C_2,C_3)\) and \(I\le C_2\). Write
\[
 b=B+.0032(1+.1),\qquad d=L+.0032\gamma,\qquad D=b+d+1,\qquad
 \bar a=.03/4+.97/8=.12875.
\]
For \(0<p<1/2\), set \(a=\min\{1,c/p\}\). Under the same inputs as before, **a weighted entropy inequality** holds:
\[
\begin{split}
 ab\,[I(P)-H(P)]+d\,[C_2(P)-H(P)]\qquad\qquad\\
 +a\sum_{j=2,3}w_j[C_j(P)-H(P)]
 \ \ge\ [Dg-(b+1-2\bar a)(1-a)]H(P).
\end{split}\tag{3}
\]
In particular
\[
 M_*(P)\ \ge\ \left[1+\frac{Dg-(b+1-2\bar a)(1-a)}{a(b+1)+d}\right]H(P).\tag{4}
\]
The factor is strictly greater than one for \(0<p<p_*\), where
\[
 p_*=\frac{c}{1-Dg/(b+1-2\bar a)}
 =\frac{168947181270000000}{434533408685163637}
 =0.3888013623192062\ldots .\tag{5}
\]
For a uniform input on a union-closed family, each term on the left of (3) is nonpositive. Thus (5) is the strongest candidate universal frequency lower bound in this draft. It exceeds .38880136. The arity-specific inequalities are a stronger target than just this small numerical improvement.

### Proof

Take \(k\) independent rows of \(P\). **Before** dilution, use the two-column marks of Section 4 to give every site the common frequency \(p_0=\max(p,c)\): the marker rate for site \(i\) is \((p_0-p_i)/(1-p_i)\), at most \(p_0<1/2\). Adjoin \(m=\lceil\sqrt k\rceil\) independent Bernoulli-\(p_0\) test sites. This is the active input. With probability \(1-a\) replace the entire word by the empty word; call this the inactive input. Now every marginal is exactly \(c\), and the entropy is at least \(akH(P)\). When a word has two possible origins the activity flag is lifted by its correct conditional law. If an experiment uses independent conditional returns, the lifts are taken independently per return under the conditional law.

Every test site is retained. Given the other coordinates, its occurrence rate is \(p_0 q\), where \(q\) is the conditional probability of activity. Its conditional entropy is therefore at least \(a h(p_0)>.5\) by concavity, since \(a\ge .7776\) and \(h(p_0)\ge h(c)>.66\). Less conditioning can only increase the entropy. The test sites are pairwise distinct and cannot be identified with other sites. Repeated ordinary columns can be removed for the comparison and reinserted as identical copies for decoding. Hence the retained block is nonempty.

Denote the four output entropies on this input by \(H_Z,H_W,H_2,H_3\). Section 4, **before** selecting the best experiment, gives
\[
 b H_Z+d H_W+\sum_jw_jH_j\ \ge\ D(1+g)akH(P). \tag{6}
\]
We next upper-bound each output entropy divided by \(k\). The cost of recording any bounded number of flags, the merged markers and all test-site bits is \(o(k)\). Given these data, the output is determined by the rowwise unions of the active original arms. Any event of probability \(o(1)\) may also be discarded at cost \(o(k)\), since the output alphabet has logarithmic size \(O(k)\) for fixed original dimension.

* **Independent union.** Conditional on two active input words the original rows in the two arms are independent. With exactly one active word the decoded rows have law \(P^{\otimes k}\). Thus
\[
 H_Z/k\le a^2 I(P)+2a(1-a)H(P)+o(1).
\]

* **Shared mask.** The two activity flags agree with probability \(1-o(1)\). If their values differ, an active arm must have no present test coordinate among the shared sites. For either arm the probability of activity and this failure is \(a(1-\theta p_0)^m\), since the distribution of an individual arm given the public mask is the original input distribution. Both-active probability is therefore \(a+o(1)\). Conditional on both arms being active, they remain conditionally i.i.d.: given the latent coins and trace one conditions each arm on the same individual event. The original-row conditional marginals may have changed, but the repair argument below gives
\[
 H_W/k\le a C_2(P)+o(1).
\]

* **Resampled pairs.** The count receipt identifies the number of active arms in the original pair with error \(o(1)\). Use estimate two if any test count equals two, one if any test count is positive but none is two, and zero otherwise. The conditional error at one active arm is \((1-p_0)^m\), and at two it is at most \((1-p_0^2)^m\). Every return has the same joint law with its receipt as the original pair. A union bound shows that with probability \(1-o(1)\) the original and all returned pairs have the same number of active arms. In particular the event that all returns have both arms active has probability \(a^2+o(1)\); the event that every return has just one active arm has probability \(2a(1-a)+o(1)\).

    On the both-active event, the first arms are conditionally i.i.d. given the receipt after conditioning each return on both of its arms being active. On the one-active event, the active word in **every** return is exactly the same word: it equals the count vector on the retained block and the original union on the exterior. The choices of the active arm within each ordered pair are conditionally independent fair choices by exchange symmetry. Thus the pool is empty with probability at least \(2^{-j}\), and otherwise is this one active word. Even after observing the arm choices, its row entropy is at most \(kH(P)+o(k)\) in the weighted average, by the same repair argument. With no active arms there is no entropy to pay. It follows that
\[
 H_j/k\le a^2 C_j(P)+2a(1-a)(1-2^{-j})H(P)+o(1).
\]

**Repair with conditional independence.** For any fixed flag event of probability \(w>0\) above, an arm known to be active has a conditional row-vector law bounded pointwise by \(P^{\otimes k}/w\). Apply the relative entropy estimate of Section 4. In the cases of two or three active conditional i.i.d. arms, the conditional row marginals of the selected arms are identical. At a given row apply the *same* maximal-coupling transition kernel to each arm, using independent private randomness. This maps the common row marginal to exactly \(P\), preserving conditional independence and identical conditional distributions. The change in union entropy is \(o(k)\) after summing the row bounds and averaging over the finitely many events. In this argument the conditional i.i.d. assertion is needed only for the all-active event of an experiment, without further conditioning on the correctness of the test-site estimator. In the one-active case, the single active word is recovered by choosing the indicated arm of the first return. Its lifted original rows are unique, because AND of the two marked duplicates recovers each original column. Thus the one-arm repair applies.

Insert the upper bounds in (6), let \(k\to\infty\), and divide by \(a\). The coefficient of \(H(P)\) gained from the single-active events after collecting terms is \((b+1-2\bar a)(1-a)\), giving (3). Equation (4) follows by bounding all three achievable entropies by \(M_*(P)\). The rational arithmetic in (5) is checked in [flags.py](flags.py).

The only external numerical input here is the one already used for (2); the flag calculation is analytic. The argument still depends on the local certificates and their indicated applicability, and (5) should be treated as a candidate until those are independently accepted.

## 7. Finite families and near-extremizers

The independent term in (3) yields a size correction and a necessary entropy condition. Let \(P\) be uniform on a union-closed family with \(N\ge2\) members. Let \(Z\) denote the union of two independent uniform members. If \(p<1/2\), the preceding bound gives \(p\ge p_*>c\). Since both conditionally i.i.d. experiments have entropy at most \(\log N\), (3) implies
\[
 p\ge p_*+\kappa\frac{D_{\rm KL}(\mathcal L(Z)\Vert P)}{\log N},
 \qquad \kappa=\frac{p_*b}{b+1-2\bar a}. \tag{7}
\]
Indeed the relative entropy is exactly \(\log N-I(P)\). Thus any sequence approaching this candidate lower bound would have to lose only a vanishing fraction of its entropy under **independent** union.

In particular, still subject to the same local inputs, the following stronger finite-size estimate holds:
\[
 \boxed{p>p_*+\frac{1}{20\log N}.} \tag{8}
\]
To see it, first assume \(p\le.42\). Choose a point \(i\) of frequency \(p\), and set \(q=1-p\). The subfamily avoiding \(i\) contains more than one set since \(qN>N/2\). It is union-closed and hence has a point \(j\) of conditional frequency \(v\ge p_*\); also \(v\le p/q\le21/29\).

When \(i\) is absent from the independent union, the two input rows have independently sampled this subfamily. The relative entropy chain rule on \(i,j\), discarding the branch where \(i\) is present, gives
\[
 D_{\rm KL}(\mathcal L(Z)\Vert P)
 \ge d(2p-p^2\Vert p)+q^2 d(2v-v^2\Vert v),
\]
where \(d\) is binary relative entropy. By Pinsker in nats the right side is at least
\[
 2[c(1-c)]^2+2(.58)^2[(21/29)(8/29)]^2.
\]
Multiplication by \(\kappa\) gives strictly more than \(1/20\), as certified in [flags.py](flags.py).

For \(p>.42\) and \(N\ge5\), use \(\log 5>1.607\). With \(N\in\{2,3,4\}\), the full union is a member. For three or four members some other nonempty member shares a point with it, so \(p\ge1/2\), which is also automatic for two members. Now use \(\log 2>.69\). This proves (8).

## 8. A weighted three-copy result by counting output types

The [variational transfer argument](../frankl_structure/transfer.md) can be strengthened for this application by controlling every output type separately. The entropy gain then transfers to a **specific feasible union law**, rather than just the largest variational value over the whole simplex.

Let \(F\) be any finite union-closed family and \(f_j\) finitely many maps from \(F\) to finite join-semilattices preserving unions as joins. For integers \(d_j\ge1\) put \(a_j=1-1/d_j\) and
\[
 \Phi(P)=H(P)-\sum_j a_j H(f_j(X)),\qquad X\sim P.
\]
Write \(\widehat\Phi\) for its least concave majorant, equivalently the largest average of \(\Phi\) among mixtures with the specified barycenter. This function is upper semicontinuous by compactness of the convex hull of the graph. For \(p<p_*\) let \(A(p)\) be the factor on the right of (4), taken equal to \(1+g\) on \([0,c]\).

Under the same local inputs, **some coupling of three copies of \(P\)** has union law \(Q\) satisfying
\[
 \widehat\Phi(Q)\ge A(p)\Phi(P). \tag{9}
\]
If \(\sum_j a_j\le1\), the left side can be replaced by \(\Phi(Q)\). Indeed \(\Phi\) is then a nonnegative linear combination of entropy and conditional entropies
\[
 \Phi(P)=(1-\sum_j a_j)H(P)+\sum_j a_j H(X\mid f_j(X)).
\]
For an important special case with two observations of weight one half each, (9) forces growth in the sum of the two conditional entropies under one and the same coupling. The three arms in (9) need not be conditionally independent.

**Proof.** Assume \(\Phi(P)>0\), since the concave majorant is nonnegative by mixing point masses. Fix a small \(\epsilon>0\). Use the row-balanced rational list type \(R\) on \(F^b\) in the transfer argument. Thus every word in its support has empirical distribution within \(\epsilon\) of \(P\), every one-coordinate marginal of \(R\) is within \(\epsilon\) of \(P\), and
\[
 \Phi_b(R)\ge b(\Phi(P)-\epsilon).
\]
For completeness these three conditions follow by conditioning \(P^{\otimes b}\) on typical empirical frequencies, which changes it by total variation tending to zero. Each projected entropy changes by \(o(b)\) by finite-alphabet continuity. Then approximate by a rational law on the same support. The notation \(\Phi_b\) applies all observations componentwise to the list.

On \(N\) sites impose equality of \(f_j\) within the groups of an independent uniform partition into groups of size \(d_j\). The solution set is union-closed. Let \(T_R\) count ordered lists of \(b\) solutions with joint type \(R\) and \(Z_q\) count individual solutions of type \(q\). The multinomial calculation in the transfer argument gives
\[
 \mathbb E T_R=\exp(N\Phi_b(R)+O(\log N))
\]
along the admissible multiples of denominators. For any joint type of the list \(U\) and one extra solution \(V\) whose marginals are \(R,q\), the increment of the exponent is at most
\[
 H(V\mid U)-\sum_j a_jH(f_j(V)\mid f_j^{\times b}(U))
 \le \mathbb E_u\Phi(\mathcal L(V\mid U=u))\le \widehat\Phi(q).
\]
Consequently
\[
 \mathbb E[T_R Z_q]\le
 \exp(N[\Phi_b(R)+\widehat\Phi(q)]+O(\log N))
\]
uniformly over all \(q\). For each type, the part of \(\mathbb E T_R\) where \(Z_q>\exp(N(\widehat\Phi(q)+\epsilon))\) is exponentially negligible. Since there are only polynomially many types, a single choice of the partitions has simultaneously
\[
 T_R\ge\exp(N(\Phi_b(R)-\epsilon)),\qquad
 Z_q\le\exp(N(\widehat\Phi(q)+\epsilon))\quad\text{for all }q .
\]

Draw a uniform list counted by \(T_R\) and select one uniformly random column \(Y\). Its entropy is at least \(b^{-1}\log T_R\) by subadditivity. Each individual site's marginal is within \(\epsilon\) of \(P\) by the row property of \(R\), and each realization of \(Y\) has empirical law within \(\epsilon\) of \(P\) by the column marginals of \(R\).

Apply (4) to the law of \(Y\) on the disjoint ground sets. Duplicating an arm if necessary gives a three-arm output \(W\) with entropy at least \(A(p+\epsilon)H(Y)\), since the factor is nonincreasing. Every output is a solution of the same constraints. Its entropy is at most
\[
 O(\log N)+N\left(\epsilon+\max_{q\text{ occurring as an output type}}\widehat\Phi(q)\right)
\]
by conditioning on the output type. Take a realization attaining that maximum. Its three input words define an empirical coupling on \(F^3\), obtained by selecting a uniform site. Each marginal is within \(\epsilon\) of \(P\), and the union law is the chosen type. Let \(N\) tend to infinity and then \(\epsilon\) tend to zero, extracting a convergent subsequence of empirical couplings. Upper semicontinuity of \(\widehat\Phi\) and continuity of \(A\) give (9).

In this result, \(b\) in the proof denotes the list length and is unrelated to the coefficient in Section 6. The transfer proof is independent of the numerical certification, taking only the dimension-free entropy gain as input.
