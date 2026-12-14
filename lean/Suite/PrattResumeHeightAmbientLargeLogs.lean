import Suite.PrattResumeHeightDiscardTail

namespace Pratt
noncomputable section

theorem pratt_log_bounds_above_nat_sqrt (M p : ℕ)
    (hT : 4≤Real.log (Real.log (M:ℝ)))
    (hM : 1<M) (hp : 1<p) (hS : Nat.sqrt M<p) :
    1≤Real.log (Real.log (p:ℝ)) ∧ 1≤Real.log (Real.log (Real.log (p:ℝ))) := by
  have hM1 : (1:ℝ)<M := by exact_mod_cast hM
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp
  have hL : 0<Real.log (M:ℝ) := Real.log_pos hM1
  have hl : 0<Real.log (p:ℝ) := Real.log_pos hp1
  have H : (M:ℝ)≤(p:ℝ)^2 := by exact_mod_cast (Nat.sqrt_lt'.mp hS).le
  have HH := Real.log_le_log (show (0:ℝ)<M by linarith) H
  rw [Real.log_pow] at HH
  push_cast at HH
  have HL := Real.log_le_log hL HH
  rw [Real.log_mul (by norm_num) hl.ne'] at HL
  have h₂ : Real.log 2≤1 := by linarith [Real.log_two_lt_d9]
  have h3 : 3≤Real.log (Real.log (p:ℝ)) := by linarith
  have he : Real.exp 1≤Real.log (Real.log (p:ℝ)) := by linarith [Real.exp_one_lt_d9]
  exact ⟨by linarith,(Real.le_log_iff_exp_le (by linarith)).mpr he⟩

#print axioms pratt_log_bounds_above_nat_sqrt
end
end Pratt
