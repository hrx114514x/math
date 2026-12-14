import Suite.PrattResumeAPEventual

namespace Pratt
noncomputable section
set_option maxHeartbeats 4000000

/-- The actual moderate-progression exception bound is negligible to every
fixed power of log Q. -/
theorem pratt_early_AP_exception_power (τ D : ℝ) (hτ : 0<τ) (hD : 0<D) :
    ∃ Q₀ : ℕ, ∀ Q≥Q₀,
      (Q:ℝ)*Real.exp (-(τ*Real.log Q/Real.log (Real.log Q))/2)≤
      (Q:ℝ)/(Real.log Q)^D := by
  let η := 11*τ/D
  have hη : 0<η := by positivity
  let V := Real.exp (Real.exp (max 2 (132/η)))
  refine ⟨⌈V⌉₊,?_⟩
  intro Q hQ
  have hQ0 : V≤(Q:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hQ)
  let L := Real.log (Q:ℝ)
  let U := Real.log L
  have hExp : Real.exp (max 2 (132/η))≤L :=
    (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hQ0)).mpr hQ0
  have hL : 0<L := (Real.exp_pos _).trans_le hExp
  have hU : 0<U := by
    have H := (Real.le_log_iff_exp_le hL).mpr hExp
    linarith [(le_max_left (2:ℝ) (132/η)).trans H]
  have H := pratt_AP_negligible_scale Q η hη hQ0
  change 22*U^2≤(11*τ/D)*L at H
  have H₁ : (22*U^2)*D≤(11*τ)*L := by
    have H₂ := mul_le_mul_of_nonneg_right H hD.le
    convert H₂ using 1
    field_simp [hD.ne']
    <;> ring
  have H₂ : D*U≤(τ*L/U)/2 := by
    apply (le_div_iff₀ (by norm_num: (0:ℝ)<2)).mpr
    apply (le_div_iff₀ hU).mpr
    nlinarith only [H₁]
  have H₃ : Real.exp (-(τ*L/U)/2)≤Real.exp (-(U*D)) :=
    Real.exp_le_exp.mpr (by linarith)
  change (Q:ℝ)*Real.exp (-(τ*L/U)/2)≤(Q:ℝ)/L^D
  rw [show (Q:ℝ)/L^D=(Q:ℝ)*(L^D)⁻¹ by ring,← Real.rpow_neg hL.le,Real.rpow_def_of_pos hL]
  exact mul_le_mul_of_nonneg_left (H₃.trans_eq (congrArg Real.exp (by unfold U;ring))) (by positivity)

#print axioms pratt_early_AP_exception_power
end
end Pratt
