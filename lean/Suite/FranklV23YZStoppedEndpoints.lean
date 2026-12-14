import Suite.FranklV22ShiftRatLog
import Suite.FranklV22ThreeCopyBinaryPinsker
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
namespace FranklV23YZStoppedEndpoints
open Real Set FranklV22ShiftRatLog
private theorem log042_rat :
    1 ≤ normalized (0.3888:ℚ) ∧ (-0.945:ℚ) ≤ lower (0.3888:ℚ) ∧
      upper (0.3888:ℚ) ≤ -0.94 := by decide +kernel
theorem log042 : (-0.945:ℝ) ≤ log 0.3888 ∧ log 0.3888 ≤ -0.94 := by
  obtain ⟨a,b,c⟩ := log042_rat
  have d := directed_log (0.3888:ℚ) (by norm_num) a
  push_cast at d
  have b' : ((-0.945:ℚ):ℝ) ≤ (lower (0.3888:ℚ):ℝ) := Rat.cast_le.mpr b
  have c' : (upper (0.3888:ℚ):ℝ) ≤ ((-0.94:ℚ):ℝ) := Rat.cast_le.mpr c
  push_cast at b' c'
  exact ⟨b'.trans d.1,d.2.trans c'⟩
noncomputable def denom (t z : ℝ) := (z+t)^2 * (-log z)
theorem denom_mono (t : ℝ) (ht : 0.038 ≤ t) (ht' : t ≤ 0.039) :
    StrictMonoOn (denom t) (Icc 0.08676 0.3888) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · intro z hz
    have hz0 : 0 < z := lt_of_lt_of_le (by norm_num) hz.1
    exact (((continuousAt_id.add continuousAt_const).pow 2).mul
      (Real.continuousAt_log hz0.ne').neg).continuousWithinAt
  · intro z hz
    have hz' : z ∈ Icc (0.08676:ℝ) 0.3888 := interior_subset hz
    have hz0 : 0 < z := lt_of_lt_of_le (by norm_num) hz'.1
    have hlog := (Real.strictMonoOn_log.monotoneOn (show z ∈ Ioi 0 from hz0)
      (show (0.3888:ℝ) ∈ Ioi 0 by norm_num) hz'.2).trans log042.2
    have htdiv : t/z ≤ 0.45 := (div_le_iff₀ hz0).2 (by linarith [hz'.1])
    have hder : HasDerivAt (denom t) ((z+t)*(2*(-log z)-1-t/z)) z := by
      have hh := ((((hasDerivAt_id z).add_const t).pow 2).mul (Real.hasDerivAt_log hz0.ne').neg)
      convert hh using 1
      field_simp [hz0.ne']
      <;> ring
    rw [hder.deriv]
    exact mul_pos (by linarith) (by linarith)
theorem first_denominator (t z : ℝ) (ht : 0.038 ≤ t) (ht' : t ≤ 0.039)
    (hz : z ∈ Icc (0.08676:ℝ) 0.3888) : denom t z < 0.174 := by
  have hle := (denom_mono t ht ht').monotoneOn hz (by constructor <;> norm_num) hz.2
  apply hle.trans_lt
  change (0.3888+t)^2 * (-log 0.3888) < 0.174
  have hsq : (0.3888+t)^2 ≤ (0.3888+0.039)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hlog : -log (0.3888:ℝ) ≤ 0.945 := by linarith [log042.1]
  calc
    _ ≤ (0.3888+t)^2*0.945 := mul_le_mul_of_nonneg_left hlog (sq_nonneg _)
    _ ≤ (0.3888+0.039)^2*0.945 := mul_le_mul_of_nonneg_right hsq (by norm_num)
    _ < _ := by norm_num
private theorem log271_rat :
    1 ≤ normalized (2.71:ℚ) ∧ upper (2.71:ℚ) ≤ 0.999 := by decide +kernel
theorem exp_one_gt271 : (2.71:ℝ) < exp 1 := by
  obtain ⟨a,b⟩ := log271_rat
  have d := (directed_log (2.71:ℚ) (by norm_num) a).2
  have b' : (upper (2.71:ℚ):ℝ) ≤ ((0.999:ℚ):ℝ) := Rat.cast_le.mpr b
  have h := d.trans b'
  push_cast at h
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mp (lt_of_le_of_lt h (by norm_num))
theorem log_square_peak (m : ℝ) (hm : 0 < m) :
    m^2*(-log m) ≤ 1/(2*exp 1) := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos (exp_pos 1) (pow_pos hm 2)))
  rw [Real.log_inv, Real.log_mul (exp_pos 1).ne' (pow_ne_zero 2 hm.ne'), Real.log_exp,
      Real.log_pow] at h
  push_cast at h
  apply (le_div_iff₀ (by positivity : 0 < 2*exp 1)).2
  have hh := (le_div_iff₀ (by positivity : 0 < exp 1*m^2)).1
    (show -2*log m ≤ 1/(exp 1*m^2) by rw [one_div]; linarith)
  linarith only [hh, show m^2 * -log m * (2*exp 1) = -2*log m*(exp 1*m^2) by ring]
theorem second_denominator (t m : ℝ) (ht : 0.038 ≤ t) (ht' : t ≤ 0.039)
    (hm : m ∈ Icc (0.6112:ℝ) 0.91324) : (m-t)^2*(-log m) < 0.171 := by
  have hm0 : 0 < m := by linarith [hm.1]
  have hlog : 0 ≤ -log m := neg_nonneg.mpr (Real.log_nonpos hm0.le (by linarith [hm.2]))
  have hsq : (m-t)^2 ≤ ((1-t)*m)^2 := by
    apply pow_le_pow_left₀ (by linarith [hm.1]) _ 2
    nlinarith [mul_nonneg (show 0 ≤ t by linarith) (show 0 ≤ 1-m by linarith [hm.2])]
  have h2 : (1-t)^2 ≤ (0.962:ℝ)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  calc
    _ ≤ ((1-t)*m)^2*(-log m) := mul_le_mul_of_nonneg_right hsq hlog
    _ = (1-t)^2*(m^2*(-log m)) := by ring
    _ ≤ (1-t)^2*(1/(2*exp 1)) := mul_le_mul_of_nonneg_left (log_square_peak m hm0) (sq_nonneg _)
    _ ≤ (0.962:ℝ)^2*(1/(2*exp 1)) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ ≤ (0.962:ℝ)^2*(1/(2*2.71)) := by
      gcongr
      exact exp_one_gt271.le
    _ < _ := by norm_num
theorem endpoint_ratios (t θ L m : ℝ) (ht : 0.038 ≤ t) (ht' : t ≤ 0.039)
    (hθ : 0.517 ≤ θ) (hL : 2.12 ≤ L)
    (hm : m ∈ Icc (0.6112:ℝ) 0.91324) :
    0.018/L < (2*θ*t^2)/((1-m+t)^2*(-log (1-m))) ∧
    0.018/L < (2*θ*t^2)/((m-t)^2*(-log m)) := by
  have hLp : 0 < L := by linarith
  have hm0 : 0 < m := by linarith [hm.1]
  have hm1 : m < 1 := by linarith [hm.2]
  have hl₀ : 0 < -log (1-m) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hl₁ : 0 < -log m := neg_pos.mpr (Real.log_neg hm0 hm1)
  have hd₀ := first_denominator t (1-m) ht ht' (by constructor <;> linarith [hm.1,hm.2])
  have hd₁ := second_denominator t m ht ht' hm
  have hn : 2*0.517*(0.038:ℝ)^2 ≤ 2*θ*t^2 := by
    gcongr
  have main (d : ℝ) (hd : 0 < d) (hub : d < 0.174) : 0.018/L < (2*θ*t^2)/d := by
    apply (div_lt_div_iff₀ hLp hd).2
    have hp : (2*0.517*(0.038:ℝ)^2)*2.12 ≤ (2*θ*t^2)*L :=
      mul_le_mul hn hL (by norm_num) ((by norm_num : (0:ℝ) ≤ 2*0.517*(0.038:ℝ)^2).trans hn)
    linarith
  constructor
  · exact main _ (mul_pos (sq_pos_of_pos (by linarith)) hl₀) hd₀
  · exact main _ (mul_pos (sq_pos_of_pos (by linarith [hm.1])) hl₁) (by linarith)
open FranklV10MaskedKLDefect FranklV10MaskedConstants
theorem endpoint_actual_binary (t t₀ θ L m : ℝ) (ht₀ : 0.038 ≤ t₀) (ht₁ : t₀ ≤ 0.039)
    (htt : t₀ ≤ t) (hθ : 0.517 ≤ θ) (hθ1 : θ < 1) (hL : 2.12 ≤ L)
    (hm : m ∈ Icc (0.6112:ℝ) 0.91324) (htm : t < m)
    (hA : θ*m/(m-t) < 1) :
    (0.018*θ/L)*bernKL m 0 < bernKL (θ*(1-m)/(1-m+t)) θ ∧
    (0.018*θ/L)*bernKL m 1 < bernKL (θ*m/(m-t)) θ := by
  have hθp : 0 < θ := by linarith
  have hLp : 0 < L := by linarith
  have hm0 : 0 < m := by linarith [hm.1]
  have hm1 : m < 1 := by linarith [hm.2]
  have hZ : 0 < 1-m := by linarith
  have ht : 0 < t := by linarith
  have hs₀ : 0 < 1-m+t₀ := by linarith
  have hs₁ : 0 < m-t₀ := by linarith
  have hd₀ : 0 < 1-m+t := by linarith
  have hd₁ : 0 < m-t := by linarith
  have hb := div_pos (mul_pos hθp hZ) hd₀
  have hb1 : θ*(1-m)/(1-m+t) < 1 := (div_lt_iff₀ hd₀).2 (by nlinarith [mul_pos (sub_pos.mpr hθ1) hZ])
  have ha := div_pos (mul_pos hθp hm0) hd₁
  have p₀ := FranklV22ThreeCopyBinaryPinsker.binary_pinsker hb hb1 hθp.le hθ1.le
  have p₁ := FranklV22ThreeCopyBinaryPinsker.binary_pinsker ha hA hθp.le hθ1.le
  have e₀ : θ-θ*(1-m)/(1-m+t) = θ*(t/(1-m+t)) := by field_simp [hd₀.ne']; ring
  have e₁ : θ*m/(m-t)-θ = θ*(t/(m-t)) := by field_simp [hd₁.ne']; ring
  have comp₀ : t₀/(1-m+t₀) ≤ t/(1-m+t) :=
    (div_le_div_iff₀ hs₀ hd₀).2 (by nlinarith [mul_nonneg hZ.le (sub_nonneg.mpr htt)])
  have comp₁ : t₀/(m-t₀) ≤ t/(m-t) :=
    (div_le_div_iff₀ hs₁ hd₁).2 (by nlinarith [mul_nonneg hm0.le (sub_nonneg.mpr htt)])
  have sq₀ : (θ*(t₀/(1-m+t₀)))^2 ≤ (θ-θ*(1-m)/(1-m+t))^2 := by
    rw [e₀]
    apply pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left comp₀ hθp.le) 2
  have sq₁ : (θ*(t₀/(m-t₀)))^2 ≤ (θ-θ*m/(m-t))^2 := by
    rw [show θ-θ*m/(m-t) = -(θ*m/(m-t)-θ) by ring, neg_sq, e₁]
    apply pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left comp₁ hθp.le) 2
  have hZlog : 0 < -log (1-m) := neg_pos.mpr (log_neg hZ (by linarith))
  have hmlog : 0 < -log m := neg_pos.mpr (log_neg hm0 hm1)
  obtain ⟨R₀,R₁⟩ := endpoint_ratios t₀ θ L m ht₀ ht₁ hθ hL hm
  have lift (d z : ℝ) (hd : 0 < d) (hz : 0 < z)
      (R : 0.018/L < (2*θ*t₀^2)/(d^2*z)) :
      (0.018*θ/L)*z < 2*(θ*(t₀/d))^2 := by
    have HH := (lt_div_iff₀ (mul_pos (sq_pos_of_pos hd) hz)).1 R
    have H := mul_lt_mul_of_pos_right HH (show 0 < θ/d^2 by positivity)
    convert H using 1 <;> field_simp [hLp.ne', hd.ne'] <;> ring
  have b0 : bernKL m 0 = -log (1-m) := by
    simp [bernKL,bitEntropy,FranklV10Coupling.entropyTerm]
  have b1 : bernKL m 1 = -log m := by
    simp [bernKL,bitEntropy,FranklV10Coupling.entropyTerm]
  rw [b0,b1]
  exact ⟨(lift _ _ hs₀ hZlog R₀).trans_le (by linarith),
    (lift _ _ hs₁ hmlog R₁).trans_le (by linarith)⟩
end FranklV23YZStoppedEndpoints
#print axioms FranklV23YZStoppedEndpoints.first_denominator
#print axioms FranklV23YZStoppedEndpoints.second_denominator
#print axioms FranklV23YZStoppedEndpoints.endpoint_ratios
#print axioms FranklV23YZStoppedEndpoints.endpoint_actual_binary
