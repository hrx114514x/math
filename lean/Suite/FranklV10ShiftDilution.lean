import Suite.FranklV10ShiftAssembly

namespace FranklV10ShiftDilution
open Real
noncomputable section

/-- Exact tensor-and-empty-set limiting step, as a finite
Archimedean contradiction rather than a hidden asymptotic rule. -/
theorem tensor_empty_log_bound {N α : ℝ} (hN : 1<N)
    (h : ∀ k : ℕ,0<k → α*(k:ℝ)*log N≤log (N^k+1)) : α≤1 := by
  by_contra hcontra
  have hα : 1<α := lt_of_not_ge hcontra
  have hlog : 0<log N := log_pos hN
  have hd : 0<(α-1)*log N := mul_pos (sub_pos.mpr hα) hlog
  obtain ⟨k,hk⟩ := exists_nat_gt (log 2/((α-1)*log N))
  have hk₀ : 0<k := by
    have hh : 0≤log 2/((α-1)*log N) := div_nonneg (log_nonneg (by norm_num)) hd.le
    exact_mod_cast hh.trans_lt hk
  have hpow : 1≤N^k := one_le_pow₀ hN.le
  have hL : log (N^k+1)≤log (2*N^k) :=
    log_le_log (by positivity) (by linarith only [hpow])
  rw [log_mul (by norm_num) (pow_ne_zero _ (by linarith : N≠0)),log_pow] at hL
  have hs := (h k hk₀).trans hL
  have hb := (div_lt_iff₀ hd).mp hk
  nlinarith only [hs,hb]

/-- The last scalar dilution implication at a prescribed cap. -/
theorem dilution_rate_bound {c p g : ℝ} (hc : 0<c) (hp : 0<p) (hg : 0<g)
    (h : (1+g)*min 1 (c/p)≤1) : c*(1+g)≤p := by
  by_cases hcp : 1≤c/p
  · rw [min_eq_left hcp,mul_one] at h
    linarith only [h,hg]
  · rw [min_eq_right (le_of_not_ge hcp)] at h
    rw [← mul_div_assoc,mul_comm (1+g) c] at h
    exact (div_le_one hp).mp h

theorem shifted_dilution_rate {N p : ℝ} (hN : 1<N) (hp : 0<p)
    (h : ∀ k : ℕ,0<k → (1+FranklV10ShiftAssembly.g)*min 1 (0.3888/p)*(k:ℝ)*log N≤log (N^k+1)) :
    0.388801100304≤p := by
  rw [← FranklV10ShiftAssembly.exact_dilution_constant]
  exact dilution_rate_bound (by norm_num) hp (by norm_num [FranklV10ShiftAssembly.g]) (tensor_empty_log_bound hN h)

end
end FranklV10ShiftDilution
#print axioms FranklV10ShiftDilution.shifted_dilution_rate
