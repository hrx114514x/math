import Suite.RankV10AffineLineMinorOrder
import Mathlib.Algebra.Polynomial.Roots

namespace PPTRank
open scoped Polynomial BigOperators
set_option maxHeartbeats 2100000

/-- A finite set of distinct genuinely restricted affine points
consumes no more than the actual degree of any nonzero restriction.
The orders used are the original multivariate jet orders. -/
theorem distinct_affine_line_orders_le_restriction_degree
    {J : Type*} [Fintype J] (u v : Fin 2 → ℂ) (t : J → ℂ)
    (ht : Function.Injective t) (k : J → ℕ) (f : MvPolynomial (Fin 2) ℂ)
    (hn : restrictAffineLinePolynomial u v f ≠ 0)
    (hf : ∀ j, f ∈ (affineJetPointIdeal (u+t j • v))^(k j)) :
    (∑ j, k j) ≤ (restrictAffineLinePolynomial u v f).natDegree := by
  classical
  let p := restrictAffineLinePolynomial u v f
  have h (j : J) : k j ≤ p.roots.count (t j) := by
    rw [Polynomial.count_roots,Polynomial.le_rootMultiplicity_iff hn]
    exact point_power_restrict_has_line_root_factor u v (t j) (k j) f (hf j)
  let S : Finset ℂ := Finset.univ.image t
  have hev : (∑ j, p.roots.count (t j)) = ∑ z ∈ S, p.roots.count z := by
    rw [show S = Finset.univ.image t from rfl,Finset.sum_image (fun a _ b _ h => ht h)]
  have hs : (∑ z ∈ S, p.roots.count z) ≤ p.roots.card := by
    calc
      _ ≤ ∑ z ∈ S ∪ p.roots.toFinset, p.roots.count z :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => Nat.zero_le _)
      _ = _ := Multiset.sum_count_eq_card (fun a ha =>
        Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
  exact (Finset.sum_le_sum fun j _ => h j).trans (hev.le.trans (hs.trans (Polynomial.card_roots' _)))

#print axioms distinct_affine_line_orders_le_restriction_degree
end PPTRank
