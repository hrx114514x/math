# The half-frequency bound implies its strict, separating equality case

Working result from the phase construction developed jointly with the Frankl review. The argument is independent of the entropy-transfer and spectral lemmas. This is an equivalence of conjectures, not a proof of Frankl's conjecture.

**Claim.** The following are equivalent.

1. Every finite union-closed family having a nonempty member has some element in at least half of its sets.
2. Every such family with distinct incidence columns, on its actual union as ground set, either is a full power set or has some element in strictly more than half of its sets.

The second statement is the strict or equality-case strengthening associated with Poonen. This note does not address his separate unique-abundant-element question.

## Elementary amplification lemma

Suppose \(F\) is finite, closed under union, contains the empty set and at least one other set, and write \(N=|F|\). Fix a list of coordinates and take a uniform \(X\in F\). Let \(a\) run over its possible traces on that list, with probabilities \(p_a\), and let
\[
 B_a=\{x\in F:\text{trace}(x)=a\},\qquad
 A_a=\{x\in F:\text{trace}(x)\supseteq a\}.
\]
Write \(D=\sum_a p_a\log(N/|A_a|)\), \(H=-\sum_a p_a\log p_a\). If \(2D>H\), an ordinary finite nontrivial union-closed family exists whose maximum frequency is strictly smaller than that of \(F\).

To prove this, use labels \(a\) with probabilities \(\alpha p_a\), a label for the singleton empty word with probability \(\tau\), and a free label for all of \(F\) with probability \(1-\alpha-\tau\). The latter two labels have ambient upper set \(F\). Take \(\alpha>0\) sufficiently small, then take \(\tau>0\) sufficiently small to ensure
\[
 \alpha H+\tau\log N < 2\alpha(1-\alpha)D,\qquad \alpha+\tau<1 .
\]
Both can be rational. Take \(r\) sufficiently large so the label probabilities times \(r\) are integers. Use as positions all distinct permutations of the corresponding multiset of \(r\) labels. Each of the \(r\) columns of this array is a mode. In a mode take the Cartesian product over positions of the indicated \(B_a\), empty singleton, or free family. These products are union-closed, and have identical cardinality. At any position the uniform mixture of the modes gives original marginal frequencies multiplied by \(1-\tau\), since the conditional laws with probabilities \(p_a\) recover the uniform law.

For every pair of distinct modes include also the Cartesian product of the intersections of their two indicated upper sets at each position. Each such product is upward inside the ambient Cartesian power of \(F\). The union of words from distinct modes belongs to the corresponding intersection product, and hence the enlarged family is union-closed. The overlap between modes also lies in this product.

Relative to the full ambient power, the loss of log cardinality per position in a single mode is \(\alpha H+\tau\log N\). In a pair product the empirical two-column distribution is sampling without replacement from the multiset, and the loss is at least \(2\alpha(1-\alpha)D\), counting just positions at which one of the labels is a trace and one is not. Indeed the without-replacement probability of such an ordered pair is the independent probability times \(r/(r-1)\). Thus pair products are exponentially smaller in the number of positions. Repeat the entire array a common number of times, still taking products and using the same mode on all repetitions. For fixed \(r\) the sum of pair sizes divided by a single mode size tends to zero, so each marginal in the enlarged family tends uniformly to its corresponding mixture marginal. Some finite repetition gives the strict descent asserted above. The free labels ensure nontriviality.

## Proof of the claim

Statement 2 implies 1 by merging duplicate columns. Assume 1. In a separating family with maximum frequency exactly \(1/2\), the empty set must be present, since adding it otherwise violates 1.

First, no bit can have frequency \(q\in(0,1/2)\). For its one-bit trace,
\[
 2D-H=q\log(1/q)-(1-q)\log(1/(1-q))>0.
\]
The expression is strictly concave on \((0,1/2)\) with zero endpoint limits. The amplification lemma would contradict 1. Hence all bits are fair.

For any two distinct bits write the probabilities of \(00,01,10,11\) in order as \(d,e,e,d\). Both \(d,e>0\) by the empty word and separation. Their upper trace probabilities are \(1,1/2,1/2,d\). Thus
\[
 2D-H=2e\log(4e).
\]
Again the lemma forbids a positive value. Hence \(e\le 1/4\), so all pairwise covariances are nonnegative.

In the subfamily with bit \(i\) absent all other bits therefore have frequencies \(2e\le1/2\). They are all nonempty on this subfamily. If there is any such bit, statement 1 and the one-bit argument imply that each frequency there equals \(1/2\). Consequently every pair of distinct bits in the original family is independent.

The zero fibre at \(i\) remains separating. If distinct remaining bits \(j,k\) coincided there, the event \(i=0,j=k=1\) would already have probability \(1/4\), the entire probability of \(j=k=1\). This contradicts the presence of the full set. Induct on the number of columns, with the one-column case immediate. The zero fibre is a full power set, and it contains exactly half the original words. The original family thus has all \(2^n\) words on its \(n\) columns, as required.

## References and scope

For background on the conjectures see [Conjecture 14 in the Bruhn–Schaudt survey](https://www.uni-ulm.de/fileadmin/website_uni_ulm/mawi.inst.081/Henning/UCSurvey.pdf) and Section 6 of [van der Hout and Roos](https://pure.tudelft.nl/ws/portalfiles/portal/282508754/JANO2026-1-2.pdf). Priority of this deduction has not been established.
