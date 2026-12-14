import Suite.FranklV10ShiftDilution
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace FranklV10ShiftLimit
open Filter Real
open scoped Topology
noncomputable section

/-- The precise tensor smoothing limit with logarithmic support/marker
overhead. Its premise is the displayed finite-count estimate, not
already the limiting conclusion. -/
theorem polynomial_overhead_disappears {N H g D A B : ℝ} (hN : 1≤N)
    (hfinite : ∀ᶠ k : ℕ in atTop,
      (1+g)*(1-D/(k:ℝ)^2)*((k:ℝ)-1)*H≤log (N^k+1)+A*log (k:ℝ)+B) :
    (1+g)*H≤log N := by
  have hi : Tendsto (fun k : ℕ => (1:ℝ)/(k:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hq : Tendsto (fun k : ℕ => D/(k:ℝ)^2) atTop (𝓝 0) := by
    have hh := (tendsto_const_nhds (x := D)).mul (hi.pow 2)
    simpa only [one_div_pow,mul_one_div,mul_zero,zero_pow (by norm_num : 2≠0)] using hh
  have hn : Tendsto (fun k : ℕ => 1-D/(k:ℝ)^2) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hq
  have hv : Tendsto (fun k : ℕ => 1-1/(k:ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hi
  have hF : Tendsto (fun k : ℕ => (1+g)*(1-D/(k:ℝ)^2)*(1-1/(k:ℝ))*H)
      atTop (𝓝 ((1+g)*H)) := by
    simpa only [mul_one] using (((tendsto_const_nhds (x := 1+g)).mul hn).mul hv).mul
      (tendsto_const_nhds (x := H))
  have hl : Tendsto (fun k : ℕ => log (k:ℝ)/(k:ℝ)) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,add_zero] using
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hR : Tendsto (fun k : ℕ => log N+A*(log (k:ℝ)/(k:ℝ))+(B+log 2)*(1/(k:ℝ)))
      atTop (𝓝 (log N)) := by
    simpa only [mul_zero,add_zero] using
      ((tendsto_const_nhds (x := log N)).add ((tendsto_const_nhds (x := A)).mul hl)).add
        ((tendsto_const_nhds (x := B+log 2)).mul hi)
  apply le_of_tendsto_of_tendsto hF hR
  filter_upwards [hfinite,eventually_gt_atTop (0:ℕ)] with k hk hk₀
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk₀
  have hpow : 1≤N^k := one_le_pow₀ hN
  have hL : log (N^k+1)≤log (2*N^k) :=
    log_le_log (by positivity) (by linarith only [hpow])
  rw [log_mul (by norm_num) (pow_ne_zero _ (by linarith : N≠0)),log_pow] at hL
  have hh : (1+g)*(1-D/(k:ℝ)^2)*((k:ℝ)-1)*H≤
      (k:ℝ)*log N+A*log (k:ℝ)+(B+log 2) := by linarith only [hL,hk]
  have he : ((1+g)*(1-D/(k:ℝ)^2)*((k:ℝ)-1)*H)/(k:ℝ)=
      (1+g)*(1-D/(k:ℝ)^2)*(1-1/(k:ℝ))*H := by
    field_simp [hkR.ne'] <;> ring
  have he' : ((k:ℝ)*log N+A*log (k:ℝ)+(B+log 2))/(k:ℝ)=
      log N+A*(log (k:ℝ)/(k:ℝ))+(B+log 2)*(1/(k:ℝ)) := by
    field_simp [hkR.ne'] <;> ring
  simpa only [he,he'] using div_le_div_of_nonneg_right hh hkR.le

end
end FranklV10ShiftLimit
#print axioms FranklV10ShiftLimit.polynomial_overhead_disappears
