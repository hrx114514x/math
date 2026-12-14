import Suite.PrattResumeEarlyLastLongWord
import Suite.PrattResumeAffinePath
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Pratt
open Filter Set Classical
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

/-- Short runs of cutoff length w^(1/32) stay in the actual
logarithmic window [w,w²], even after a long multiplier start. -/
theorem pratt_early_small_retained_log_window (w : ℝ) (hw : 1000000≤w)
    {q r j : ℕ} (hRun : PrattEarlyShortRun q r j)
    (hLo : w≤Real.log (q:ℝ)) (hHi : Real.log (q:ℝ)≤3*w^(4/3:ℝ))
    (hj : (j:ℝ)≤w^(1/32:ℝ)) :
    w≤Real.log (r:ℝ) ∧ Real.log (r:ℝ)≤w^2 := by
  have hw0 : 0<w := by linarith
  have hw1 : 1≤w := by linarith
  have mono {q r j : ℕ} (H : PrattEarlyShortRun q r j) : q≤r := by
    induction H with
    | empty q => exact le_rfl
    | @step q u r j hqu hur ih =>
      obtain ⟨_,_,m,hm,hE,_⟩ := hqu
      have H : q≤u := by rw [hE]; exact (Nat.le_mul_of_pos_left q hm).trans (Nat.le_succ _)
      exact H.trans ih
  have hrs := mono hRun
  have hq0 : (0:ℝ)<q := by
    by_contra! h; have H : q=0 := by exact_mod_cast (le_antisymm h (by positivity))
    rw [H,Nat.cast_zero,Real.log_zero] at hLo
    linarith
  refine ⟨hLo.trans (Real.log_le_log hq0 (by exact_mod_cast hrs)),?_⟩
  have hR₄ := pratt_early_short_run_quarter hRun
  have hqL := Real.log_natCast_nonneg q
  have hrL := Real.log_natCast_nonneg r
  have hQ : (Real.log (q:ℝ))^(1/4:ℝ)≤3*w^(1/3:ℝ) := by
    refine (Real.rpow_le_rpow hqL hHi (by norm_num)).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤3) (Real.rpow_nonneg hw0.le _),←Real.rpow_mul hw0.le,
      show (4/3:ℝ)*(1/4)=1/3 by norm_num]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1:ℝ)≤3) (by norm_num : (1/4:ℝ)≤1))) (by positivity)
  have hJ := hj.trans (Real.rpow_le_rpow_of_exponent_le hw1 (show (1/32:ℝ)≤1/3 by norm_num))
  have hR' : (Real.log (r:ℝ))^(1/4:ℝ)≤4*w^(1/3:ℝ) := by linarith only [hR₄,hQ,hJ]
  have hP := pow_le_pow_left₀ (Real.rpow_nonneg hrL _) hR' 4
  rw [←Real.rpow_natCast,←Real.rpow_mul hrL,show (1/4:ℝ)*(4:ℕ)=1 by norm_num,Real.rpow_one] at hP
  rw [mul_pow,←Real.rpow_natCast (w^(1/3:ℝ)) 4,←Real.rpow_mul hw0.le,
    show (1/3:ℝ)*(4:ℕ)=4/3 by norm_num] at hP
  norm_num at hP
  have hW : 256≤w^(2/3:ℝ) := by
    have hT : (1000000:ℝ)^(2/3:ℝ)=10000 := by
      rw [show (1000000:ℝ)=(100:ℝ)^3 by norm_num,←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤100)]
      norm_num [Real.rpow_two]
    have H := Real.rpow_le_rpow (show (0:ℝ)≤1000000 by norm_num) hw (by norm_num : (0:ℝ)≤2/3)
    rw [hT] at H
    linarith
  apply hP.trans
  calc
    256*w^(4/3:ℝ)≤w^(2/3:ℝ)*w^(4/3:ℝ) := mul_le_mul_of_nonneg_right hW (by positivity)
    _ = _ := by rw [←Real.rpow_add hw0,show (2/3:ℝ)+4/3=2 by norm_num,Real.rpow_two]

#print axioms pratt_early_small_retained_log_window
end
end Pratt
