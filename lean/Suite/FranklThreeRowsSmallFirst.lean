import Suite.FranklScalarThreeObservation
import Suite.FranklPivotEasy

namespace FranklThreeRowsSmallFirst
open Real FranklPivotPrice

/-- The full three-row scalar inequality with unrestricted final coefficient,
when the first coefficient is at most 1/3. The hypotheses are the original
unnormalized prefix budgets. -/
theorem three_rows_small_first {x y z c d M : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hyz : z ≤ y)
    (hc : 0 ≤ c) (hc' : c ≤ 1/3) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (h₁ : x ≤ M) (h₂ : y+c*x ≤ M) (h₃ : z+c*x+d*y ≤ M) :
    (log x+log y+log z)/3 + charge 3 1 c + charge 3 2 d ≤ log M := by
  have hM : 0 < M := hx.trans_le h₁
  have hnorm : 1 ≤ M/x := (le_div_iff₀ hx).mpr (by simpa)
  have ht : max (y/x) (z/x+d*(y/x)) ≤ M/x-c := by
    apply max_le
    · have hd₂ := (div_le_div_iff_of_pos_right hx).mpr h₂
      rw [add_div,mul_div_cancel_right₀ _ hx.ne'] at hd₂
      linarith
    · have hd' := (div_le_div_iff_of_pos_right hx).mpr h₃
      rw [add_div,add_div,mul_div_cancel_right₀ _ hx.ne',mul_div_assoc] at hd'
      linarith
  have h := FranklScalarThreeObservation.three_term_observation hnorm
    (div_pos hy hx) (div_pos hz hx) (div_le_div_of_nonneg_right hyz hx.le) hc hc' hd hd' ht
  rw [log_div hy.ne' hx.ne',log_div hz.ne' hx.ne',log_div hM.ne' hx.ne'] at h
  have hg1 : charge 3 1 c ≤ -(2/3)*log (1-c) := by
    unfold charge
    rw [if_neg (by linarith : c ≠ 1)]
    apply (min_le_right _ _).trans
    ring_nf <;> exact le_rfl
  have he : charge 2 1 d =
      (if d=1 then log 2*d else min (log 2*d) (-log (1-d)/2)) := by
    unfold charge harmonic
    norm_num
    split_ifs <;> ring_nf
  have hs := suffix_charge_scale (m := 3) (i := 2) (k := 1)
    (by norm_num) (by norm_num) (by norm_num) hd
  norm_num at hs
  rw [he] at hs
  linarith

end FranklThreeRowsSmallFirst

#print axioms FranklThreeRowsSmallFirst.three_rows_small_first
