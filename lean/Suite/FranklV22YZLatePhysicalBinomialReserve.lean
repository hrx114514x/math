import Suite.FranklV22YZEarlyRawTransfer
import Mathlib.Data.Complex.ExponentialBounds

namespace FranklV22YZLatePhysicalBinomialReserve
open Real Set
open FranklV22YZEarlyRawTransfer (sourceA)

/-- The actual omission-log coefficient from Appendix B.5, Step 3. -/
noncomputable def xi (a m : ℝ) :=
  log (m*m+2*a*m*(1-m)) / log (m*m)

theorem log_survival_weighted_lower {m : ℝ} (hm : 0<m) :
    m-1≤m*log m := by
  have Z := log_le_sub_one_of_pos (inv_pos.mpr hm)
  rw [log_inv] at Z
  have T := mul_le_mul_of_nonneg_left Z hm.le
  have C : m*(m⁻¹-1)=1-m := by field_simp [hm.ne'] <;> ring
  rw [C] at T
  linarith

/-- Avoid an integral proof: the logarithm's tangent at one and the analogous
bound for its inverse already imply the exact lower sliding coefficient. -/
theorem actual_xi_pointwise_lower {a m : ℝ} (hm : m∈Ioo (0:ℝ) 1)
    (ha : 0≤a) (ha' : a≤1/2) :
    (1+(1-2*a)*m)/2≤xi a m := by
  let d := 1-2*a
  have d0 : 0≤d := by dsimp [d]; linarith
  have u0 : 0<2*a+d*m := by
    have E : 2*a+d*m=m+2*a*(1-m) := by dsimp [d]; ring
    rw [E]
    exact add_pos_of_pos_of_nonneg hm.1 (mul_nonneg (by positivity) (sub_nonneg.mpr hm.2.le))
  have U := log_le_sub_one_of_pos u0
  have P := mul_le_mul_of_nonneg_left (log_survival_weighted_lower hm.1) d0
  have F : 2*a+d*m-1=d*(m-1) := by dsimp [d]; ring
  have W : log (2*a+d*m)≤d*m*log m := by rw [F] at U; linarith only [U,P]
  have L : log m<0 := log_neg hm.1 hm.2
  have N : log (m*m)<0 := by rw [log_mul hm.1.ne' hm.1.ne']; linarith
  have E : m*m+2*a*m*(1-m)=m*(2*a+d*m) := by dsimp [d]; ring
  unfold xi
  rw [E]
  apply (le_div_iff_of_neg N).2
  rw [log_mul hm.1.ne' u0.ne',log_mul hm.1.ne' hm.1.ne']
  change _ ≤ _
  linear_combination W

noncomputable def xiMixed (m : ℝ) := 0.03*xi (1/4) m+0.97*xi (1/8) m

theorem actual_mixed_xi_gt_072 {m : ℝ} (hm : 0.6112≤m) (hm' : m<1) :
    0.72<xiMixed m := by
  have I : m∈Ioo (0:ℝ) 1 := ⟨by linarith,hm'⟩
  have A := actual_xi_pointwise_lower (a:=1/4) I (by norm_num) (by norm_num)
  have B := actual_xi_pointwise_lower (a:=1/8) I (by norm_num) (by norm_num)
  unfold xiMixed
  linarith

theorem actual_sourceA_lt_058 : sourceA<0.58 := by
  have L : (2/3:ℝ)<log 2 :=
    (by norm_num : (2/3:ℝ)<0.6931471803).trans log_two_gt_d9
  have H4 := FranklV10MaskedJensen.bit_entropy_le_log_two
    (u:=(1/4:ℝ)) (by norm_num) (by norm_num)
  have Y := log_survival_weighted_lower (m:=(1-1/8:ℝ)) (by norm_num)
  have E8 : log (1/8:ℝ)=-3*log 2 := by
    rw [show (1/8:ℝ)=(2^3:ℝ)⁻¹ by norm_num,log_inv,log_pow]
    norm_num
  have H8 : FranklV10MaskedConstants.bitEntropy (1/8:ℝ)≤(3/8:ℝ)*log 2+1/8 := by
    unfold FranklV10MaskedConstants.bitEntropy FranklV10Coupling.entropyTerm
    rw [E8]
    linarith only [Y]
  unfold sourceA
  apply (div_lt_iff₀ (by linarith : (0:ℝ)<log 2)).2
  linarith only [L,H4,H8]

theorem actual_reserve_B_admissible {m B : ℝ} (hm : 0.6112≤m) (hm1 : m<1) :
    B < B-sourceA+xiMixed m := by
  linarith [actual_mixed_xi_gt_072 hm hm1,actual_sourceA_lt_058]

end FranklV22YZLatePhysicalBinomialReserve
#print axioms FranklV22YZLatePhysicalBinomialReserve.actual_mixed_xi_gt_072
