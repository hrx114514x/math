# Irredundant union representations and an entropy deficit

The [two-copy formulation](companion/quantitative.md) asks whether the expected log size of the family of *distinct outputs* dominates a certain expression. The following gives the full expression with a multiplicity correction. Neither the families nor their common alphabet require additional structure beyond finiteness.

Let \(A,B\) be nonempty families of subsets of a finite set \(U\). A pair \((z,w)\in A\times B\) is irredundant if neither word can be replaced by a proper subset in its own family while keeping its union with the other word unchanged. Write \(I(A,B)\) for the set of irredundant pairs. Fix arbitrary orders on the coordinates, possibly different for the two families. For \(X,Y\) independent and uniform on \(A,B\) let
\[
 t_i(A)=H(X_i\mid X_{<i}),\qquad p_i(A)=\Pr(i\in X),
\]
and similarly for \(B\). Then
\[
\boxed{\log |I(A,B)|
 \ \ge\ \sum_i t_i(A)(1-p_i(B))
          +\sum_i t_i(B)(1-p_i(A)).}
\tag{1}
\]

**Proof.** Given \(X,Y\), choose by a deterministic rule a minimal \(Z\subseteq X\) in \(A\) with \(Z\cup Y=X\cup Y\). Then choose a minimal \(W\subseteq Y\) in \(B\) with \(Z\cup W=Z\cup Y\). The pair is irredundant. A further reduction of \(Z\) would also have worked with the larger \(Y\). In the first step the lost entropy is
\[
 H(X\mid Z,Y)\le H(X\mid X_{U\setminus Y},Y)
 \le \sum_i p_i(B)t_i(A).
\]
Indeed outside the mask \(Y\) the old bits of \(X\) are known, and conditioning on extra bits can only decrease entropy on the remaining sites.

The second mask \(Z\) is no longer independent of \(Y\). The following calculation avoids such an assumption. Put \(\ell_i(Y)=-\log\Pr(Y_i\mid Y_{<i})\), evaluated at the actual word. Its mean is \(t_i(B)\). Outside \(Z\) the original \(Y_i\) is determined by \(Z,W\). On the remaining sites, using the original next-bit law costs at least the entropy conditional on \(Z,W,Y_{<i}\), by nonnegativity of relative entropy. Hence
\[
 H(Y\mid Z,W)
 \le \mathbb E\sum_{i\in Z}\ell_i(Y)
 \le \mathbb E\sum_{i\in X}\ell_i(Y)
 = \sum_i p_i(A)t_i(B).
\]
The second inequality uses \(Z\subseteq X\), the last equality uses independence. Since the two steps are deterministic, subtracting the two losses from \(H(X,Y)\) gives (1) via \(H(Z,W)\le\log|I(A,B)|\).

**Multiple inputs.** For independent uniform \(X^j\in A_j\), minimize the inputs successively against the union of all the other current inputs. Each current mask is contained in the union of the other original inputs. The same logarithmic loss calculation, conditioning also on those current inputs, proves
\[
 \log |I(A_1,\ldots,A_k)|
 \ge \sum_j\sum_i t_i(A_j)\prod_{l\ne j}(1-p_i(A_l)).
\]
Here the irredundancy requirement is imposed on every coordinate of the tuple of words.

**Application and missing term.** For independent copies \(A,B\) of any random family with largest mean bit frequency \(p\), (1) gives
\[
 \mathbb E\log |I(A,B)|\ge 2(1-p)\mathbb E\log|A|.
\]
It also bounds the entropy of the specific reduced pair \((Z,W)\), conditional on the two families. For distinct outputs that last bound must be corrected by the entropy of the reduced pair given its union, unless additional slack is available. With \(A=B=\{\emptyset,\{1\}\}\), three irredundant pairs produce only two unions. This is why the result is not a solution to the conjecture.
