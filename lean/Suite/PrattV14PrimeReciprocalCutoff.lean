import Suite.PrattV14PrimeReciprocalGlobal
import Suite.PrattV14EulerProfile

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000

theorem prime_reciprocal_cutoff_loglog (Z : ℕ) (hZ : 2≤Z) :
    (∑ p∈cutoffPrimes Z,(p:ℝ)⁻¹) ≤
      1/2+2*(1+Real.log (Real.log (Z:ℝ)/Real.log 2)) := by
  have hZ0 : Z≠0 := by omega
  let J := Z.log2
  have hJ : 0<J := (Nat.le_log2 hZ0).mpr (by simpa using hZ)
  have hPow : 2^J≤Z := Nat.log2_self_le hZ0
  have hBig : Z≤2^(J+1) := Nat.lt_log2_self.le
  have H := prime_reciprocal_global_dyads (cutoffPrimes Z) J hJ (fun p hp =>
    ⟨(Finset.mem_filter.mp hp).2,
      (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)).trans hBig⟩)
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hLog := Real.log_le_log (show (0:ℝ)<((2^J:ℕ):ℝ) by positivity)
    (show ((2^J:ℕ):ℝ)≤(Z:ℝ) by exact_mod_cast hPow)
  rw [Nat.cast_pow,Real.log_pow] at hLog
  have Hr : (J:ℝ)≤Real.log (Z:ℝ)/Real.log 2 := (le_div_iff₀ hlog).mpr hLog
  have Hr' := Real.log_le_log (show (0:ℝ)<(J:ℝ) by exact_mod_cast hJ) Hr
  linarith

#print axioms prime_reciprocal_cutoff_loglog
end
end Pratt
