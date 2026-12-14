import Suite.PrattV40QuantitativeGeometricStageWindows
import Mathlib.Data.Complex.Exponential

namespace QuantitativePratt
open scoped BigOperators
noncomputable section

/-- Every old-deficiency window is uniformly long compared to A,
at the exact recurrence scale and for all μ≤A. -/
theorem source_old_deficiency_windows_long (A v ni mu : ℝ)
    (hA : 1 ≤ A) (hv : Real.exp (10*A) ≤ v) (hni : v ≤ ni)
    (hμ : 0 < mu) (hμA : mu ≤ A) :
    100*A^2 ≤ (⌈10*v/mu⌉₊:ℝ) ∧ 100*A^2 ≤ (⌈4*ni/mu⌉₊:ℝ) := by
  have hT := Real.pow_div_factorial_le_exp (10*A) (show 0≤10*A by linarith) 3
  norm_num at hT
  have hV : 100*A^3 ≤ v := by
    have hn := pow_nonneg (show 0≤A by linarith) 3
    nlinarith
  have hm : (100*A^2)*mu ≤ 100*A^3 := by
    calc
      _ ≤ (100*A^2)*A := mul_le_mul_of_nonneg_left hμA (by positivity)
      _ = _ := by ring
  have hv' : 0 ≤ v := (Real.exp_nonneg _).trans hv
  have hni' : 0 ≤ ni := hv'.trans hni
  constructor
  · refine ((le_div_iff₀ hμ).mpr (hm.trans (hV.trans ?_))).trans (Nat.le_ceil _)
    linarith
  · refine ((le_div_iff₀ hμ).mpr (hm.trans ((hV.trans hni).trans ?_))).trans (Nat.le_ceil _)
    linarith

theorem source_rare_clock_exponential_requirement (A θ l : ℝ)
    (hA : 0 < A) (hθ : 0 < θ) (hAθ : 1 ≤ 25*θ*A) (hl : 100*A^2 ≤ l) :
    let d := l/(2*A)
    0 < d ∧ Real.exp (-d) ≤ θ*d/2 := by
  intro d
  have hd : 50*A ≤ d := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hA)).mpr
    nlinarith
  have hdl : 0 < d := by linarith
  refine ⟨hdl,(Real.exp_le_one_iff.mpr (by linarith)).trans ?_⟩
  have hh := mul_le_mul_of_nonneg_left hd hθ.le
  nlinarith

#print axioms source_old_deficiency_windows_long
#print axioms source_rare_clock_exponential_requirement
end
end QuantitativePratt

