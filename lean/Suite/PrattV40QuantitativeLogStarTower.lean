import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

namespace QuantitativePratt
open Filter Classical
noncomputable section

/-- Entry thresholds for the manuscript's log-star, with stopping value 1. -/
def sourceLogStarTower : ℕ → ℝ
  | 0 => 1
  | j+1 => Real.exp (sourceLogStarTower j)

theorem sourceLogStarTower_linear : ∀ j : ℕ, (j:ℝ)+1 ≤ sourceLogStarTower j := by
  intro j
  induction j with
  | zero => norm_num [sourceLogStarTower]
  | succ j ih =>
    simp only [Nat.cast_succ,sourceLogStarTower]
    linarith [Real.add_one_le_exp (sourceLogStarTower j)]

theorem sourceLogStarTower_step (j : ℕ) : sourceLogStarTower j ≤ sourceLogStarTower (j+1) := by
  change sourceLogStarTower j ≤ Real.exp (sourceLogStarTower j)
  linarith [Real.add_one_le_exp (sourceLogStarTower j)]

theorem sourceLogStarTower_monotone : Monotone sourceLogStarTower :=
  monotone_nat_of_le_succ sourceLogStarTower_step

theorem sourceLogStar_exists (x : ℝ) : ∃ j : ℕ,x ≤ sourceLogStarTower j := by
  obtain ⟨j,hj⟩ := exists_nat_gt x
  exact ⟨j,hj.le.trans (by linarith [sourceLogStarTower_linear j])⟩

noncomputable def sourceLogStar (x : ℝ) : ℕ := Nat.find (sourceLogStar_exists x)

theorem sourceLogStar_le_iff {x : ℝ} {j : ℕ} : sourceLogStar x ≤ j ↔ x ≤ sourceLogStarTower j := by
  constructor
  · exact fun h => (Nat.find_spec (sourceLogStar_exists x)).trans (sourceLogStarTower_monotone h)
  · exact Nat.find_min' (sourceLogStar_exists x)

theorem sourceLogStar_exact_recursion {x : ℝ} (hx : 1 < x) :
    sourceLogStar x = sourceLogStar (Real.log x)+1 := by
  have hx0 : 0 < x := by linarith
  have h (j : ℕ) : sourceLogStar x ≤ j+1 ↔ sourceLogStar (Real.log x) ≤ j := by
    rw [sourceLogStar_le_iff,sourceLogStar_le_iff,sourceLogStarTower]
    exact (Real.log_le_iff_le_exp hx0).symm
  have hpos : 0 < sourceLogStar x := by
    by_contra! H
    have he : sourceLogStar x ≤ 0 := by omega
    have hh := sourceLogStar_le_iff.mp he
    exact (not_le_of_gt hx) hh
  have H1 := (h _).mpr (le_refl (sourceLogStar (Real.log x)))
  have H2 := (h (sourceLogStar x-1)).mp (by omega)
  omega

theorem sourceLogStar_eventually_large (k : ℕ) :
    ∀ᶠ x : ℝ in atTop,k ≤ sourceLogStar x := by
  filter_upwards [eventually_gt_atTop (sourceLogStarTower k)] with x hx
  by_contra! h
  exact (not_le_of_gt hx) (sourceLogStar_le_iff.mp h.le)

theorem sourceLogStarTower_exponential : ∀ j : ℕ, (2:ℝ)^j ≤ sourceLogStarTower j := by
  intro j
  induction j with
  | zero => simp [sourceLogStarTower]
  | succ j ih =>
    have he : 2*sourceLogStarTower j ≤ Real.exp (sourceLogStarTower j) := by
      have h1 := Real.add_one_le_exp (sourceLogStarTower j / 2)
      have h2 := mul_le_mul h1 h1 (by linarith [sourceLogStarTower_linear j]) (Real.exp_nonneg _)
      rw [← Real.exp_add] at h2
      have half : sourceLogStarTower j/2+sourceLogStarTower j/2=sourceLogStarTower j := by ring
      rw [half] at h2
      nlinarith [sq_nonneg (sourceLogStarTower j-2)]
    rw [sourceLogStarTower,pow_succ,mul_comm]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans he

#print axioms sourceLogStar_exact_recursion
#print axioms sourceLogStarTower_exponential
end
end QuantitativePratt
