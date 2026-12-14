import Suite.GlueSeedExtreme
import Suite.GlueSeedLocal
import Suite.GlueSeedProducts

namespace LeanSuite.GlueSeed
open scoped Matrix ComplexOrder BigOperators
set_option maxHeartbeats 0

/-- The original shift seed lemma: PPT, both ranks and local ranks,
entanglement, extremality in the full complex PPT cone, and a nonzero product
direction at every nonzero complex slope in both ranges. Distinct slopes
cannot determine the same direction by shift_seed_distinct_slopes. -/
theorem original_shift_seed (n : ℕ) (hn : 3 ≤ n) :
    let X := seed (shift n) (uCol n)
    X.PosSemidef ∧ (ptFirst X).PosSemidef ∧
    X.rank = n+2 ∧ (ptFirst X).rank = n+2 ∧
    (reducedFirst X).rank = 2 ∧ (reducedSecond X).rank = n+1 ∧
    (¬ ∃ (m : ℕ) (a b : Fin m → ℂ) (z : Fin m → IX n → ℂ),
      X = ∑ j, pureOuter (productVec (a j) (b j) (z j))) ∧
    (∀ Y Z : MX n, Y+Z=X → Y.PosSemidef → Z.PosSemidef →
      (ptFirst Y).PosSemidef → (ptFirst Z).PosSemidef →
      ∃ r : ℝ, 0 ≤ r ∧ Y = (r:ℂ) • X) ∧
    (∀ a : ℂ, a ≠ 0 →
      (∃ z : IX n → ℂ, z ≠ 0 ∧ productVec 1 a z ∈ LinearMap.range X.mulVecLin) ∧
      (∃ z : IX n → ℂ, z ≠ 0 ∧ productVec 1 a z ∈ LinearMap.range (ptFirst X).mulVecLin)) := by
  obtain ⟨h1,h2,h3,h4⟩ := shift_seed_ppt_birank n hn
  obtain ⟨h5,h6⟩ := shift_seed_full_local_rank n hn
  exact ⟨h1,h3,h2,h4,h5,h6,shift_seed_not_separable n hn,
    shift_seed_extreme_ray n hn, shift_seed_product_families n hn⟩

#print axioms original_shift_seed
end LeanSuite.GlueSeed
