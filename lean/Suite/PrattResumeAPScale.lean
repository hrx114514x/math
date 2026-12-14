import Suite.PrattV14MomentSourceScale

namespace Pratt
noncomputable section

/-- The auxiliary scale assumptions in the explicit AP proof are automatic once Q
    exceeds a single absolute constant. -/
theorem pratt_ap_large_Q_log_conditions (Q : ℕ)
    (hQ : Real.exp (10000 + Real.exp 2) ≤ (Q:ℝ)) :
    0 < Q ∧ 2 ≤ Real.log (Real.log (Q:ℝ)) ∧
      Real.log (Real.log (Q:ℝ)) ≤ Real.log (Q:ℝ)/48 := by
  have hQ' : 0 < (Q:ℝ) := (Real.exp_pos _).trans_le hQ
  have hL : 10000 + Real.exp 2 ≤ Real.log (Q:ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (10000 + Real.exp 2)) hQ
  have hEpos := Real.exp_pos (2:ℝ)
  let L := Real.log (Q:ℝ)
  change 0 < Q ∧ 2 ≤ Real.log L ∧ Real.log L ≤ L/48
  have hLP : 0 < L := by linarith
  have hS' : (Real.sqrt L)^2 = L := Real.sq_sqrt hLP.le
  have hSlo : 100 ≤ Real.sqrt L := by
    nlinarith [Real.sqrt_nonneg L]
  have hSpos : 0 < Real.sqrt L := by linarith
  have hlog : Real.log L = 2 * Real.log (Real.sqrt L) := by
    calc
      _ = Real.log ((Real.sqrt L)^2) := by rw [hS']
      _ = _ := by rw [Real.log_pow]; norm_num
  have hAux : 96 * Real.sqrt L ≤ L := by nlinarith
  have hSLog := Real.log_le_sub_one_of_pos hSpos
  have hE : Real.exp 2 ≤ L := by
    linarith
  exact ⟨by exact_mod_cast hQ', Real.le_log_iff_exp_le hLP |>.mpr hE, by linarith⟩

#print axioms pratt_ap_large_Q_log_conditions
end
end Pratt
