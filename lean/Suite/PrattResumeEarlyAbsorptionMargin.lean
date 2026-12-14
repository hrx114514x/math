import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Pratt
noncomputable section

/-- Positive room in the last-long-link absorption coefficient when
the tail contribution is sufficiently small. -/
theorem pratt_early_absorption_margin (z σ : ℝ) (hz : 0<z) (h : z<σ) :
    ∃ ε τ η : ℝ,0<ε ∧ 0<τ ∧ 0<η ∧ z*(1/σ+ε)+τ≤1-η := by
  have hσ := hz.trans h
  have hr : z/σ<1 := (div_lt_one hσ).mpr h
  let d := 1-z/σ
  have hd : 0<d := sub_pos.mpr hr
  refine ⟨d/(4*z),d/4,d/2,div_pos hd (by positivity),by positivity,by positivity,?_⟩
  have H : z*(d/(4*z))=d/4 := by field_simp [hz.ne']; ring
  rw [mul_add,H,mul_one_div]
  unfold d
  ring_nf
  exact le_rfl

#print axioms pratt_early_absorption_margin
end
end Pratt
