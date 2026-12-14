import Suite.MatroidV10PrivateHeavyBudget
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators
namespace MatroidBounds
noncomputable section
variable {V E : Type}

theorem private_heavy_log_lower (z : ℝ) (hz : 1/2≤z) (h1 : z≤1) :
    -2*(1-z)≤Real.log z := by
  have hPos : 0<z := by linarith
  have hLog := Real.log_le_sub_one_of_pos (inv_pos.mpr hPos)
  rw [Real.log_inv] at hLog
  have hRecip : z⁻¹-1≤2*(1-z) := by
    have hInv : z⁻¹-1=(1-z)/z := by field_simp [hPos.ne']
    rw [hInv]
    apply (div_le_iff₀ hPos).mpr
    have hh := mul_nonneg (show 0≤2*z-1 by linarith) (sub_nonneg.mpr h1)
    nlinarith only [hh]
  linarith only [hLog,hRecip]

/-- Section 2 product bound from own-group heavy loads. -/
theorem private_heavy_slot_product_lower
    (T : Finset V) (p : V → ℝ) (C : ℝ)
    (hP : ∀ a∈T,1/2≤p a ∧ p a≤1)
    (hC : (∑ a∈T,(1-p a))≤C) :
    Real.exp (-2*C)≤(∏ a∈T,p a) := by
  classical
  have hSum : (-2:ℝ)*(∑ a ∈ T,(1-p a)) = (∑ a ∈ T,(-2:ℝ)*(1-p a)) :=
    Finset.mul_sum T (fun a => (1-p a)) (-2:ℝ)
  have hEach := Finset.sum_le_sum (s := T) (fun a ha => private_heavy_log_lower (p a) (hP a ha).1 (hP a ha).2)
  have hLog : (-2:ℝ)*C ≤ (∑ a ∈ T,Real.log (p a)) := by linarith only [hSum,hEach,hC]
  apply (Real.exp_le_exp.mpr hLog).trans
  rw [Real.exp_sum]
  exact le_of_eq (Finset.prod_congr rfl (fun a ha => Real.exp_log (by linarith only [(hP a ha).1])))

/-- Literal finite final parameter choice of private slots Section 2.
With `eps=e^(-2C)/(64(C+1))`, the stated threshold absorbs the fully
rounded residual term, yielding the paper's quarter. -/
theorem private_heavy_rounding_constant (C k R F penalty Y : ℝ)
    (hC : 0≤C) (hk : 0≤k)
    (hF : Real.exp (-2*C)*k/2≤F) (hPenalty : penalty≤4*C*k)
    (hR : R≤Real.exp (-2*C)*k/8)
    (hY : F-2*(Real.exp (-2*C)/(64*(C+1)))*penalty-R≤Y) :
    Real.exp (-2*C)*k/4≤Y := by
  have hDen : 0<64*(C+1) := by positivity
  have hRound := mul_le_mul_of_nonneg_left hPenalty
    (show 0≤2*(Real.exp (-2*C)/(64*(C+1))) by positivity)
  have hScaled : 2*(Real.exp (-2*C)/(64*(C+1)))*(4*C*k)≤Real.exp (-2*C)*k/8 := by
    have hPos : 0<Real.exp (-2*C) := Real.exp_pos _
    have hK : 0≤Real.exp (-2*C)*k := mul_nonneg hPos.le hk
    calc
      _ = (Real.exp (-2*C)*k)*C/(8*(C+1)) := by field_simp [show C+1≠0 by linarith]; ring
      _ ≤ _ := (div_le_iff₀ (show 0<8*(C+1) by positivity)).mpr (by nlinarith)
  linarith

#print axioms private_heavy_log_lower
#print axioms private_heavy_slot_product_lower
#print axioms private_heavy_rounding_constant
end
end MatroidBounds
