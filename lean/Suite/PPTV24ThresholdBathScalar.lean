import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic
namespace LeanSuite.PPTSlot
noncomputable section

def thresholdBathDamping (l t : ℝ) := Real.exp (-((Real.log (l+1)+1)*t))

theorem threshold_bath_time_one_weight (l : ℝ) (l0 : 0<l) :
    thresholdBathDamping l 1< (l+1)⁻¹ := by
  rw [thresholdBathDamping,mul_one,neg_add,Real.exp_add,Real.exp_neg (Real.log _),
    Real.exp_log (by linarith)]
  have h : Real.exp (-1)<1 := Real.exp_lt_one_iff.mpr (by norm_num)
  simpa using mul_lt_mul_of_pos_left h (inv_pos.mpr (show 0<l+1 by linarith))

theorem threshold_bath_half_formula (l : ℝ) (l0 : 0<l) :
    thresholdBathDamping l (1/2)=Real.exp (-(1/2))/Real.sqrt (l+1) := by
  let r := Real.sqrt (l+1)
  have a : 0<l+1 := by linarith
  have b : 0<r := Real.sqrt_pos.2 a
  have c : r^2=l+1 := Real.sq_sqrt a.le
  have h : Real.exp (Real.log (l+1)/2)=r := by
    have e : Real.exp (Real.log (l+1)/2)^2=l+1 := by
      rw [pow_two,←Real.exp_add,show Real.log (l+1)/2+Real.log (l+1)/2=Real.log (l+1) by ring,Real.exp_log a]
    exact le_antisymm
      (le_of_sq_le_sq (by rw [e,c]) b.le)
      (le_of_sq_le_sq (by rw [e,c]) (Real.exp_nonneg _))
  rw [thresholdBathDamping,
    show -((Real.log (l+1)+1)*(1/2))=-(1/2)+ -(Real.log (l+1)/2) by ring,
    Real.exp_add,Real.exp_neg (Real.log (l+1)/2),h]
  rfl

theorem threshold_bath_half_negative (γ b : ℝ) (γ0 : 0≤γ) (b0 : 0≤b) :
    ∃ L : ℕ, ∀ l : ℕ, L≤l →
      Real.exp (-γ/2)*(-thresholdBathDamping l (1/2)+(1-thresholdBathDamping l (1/2))/l)
      +(1-Real.exp (-γ/2))/(b+l)<0 := by
  let a := Real.exp (-γ/2)
  let c := a*Real.exp (-(1/2))/2
  have a0 : 0<a := Real.exp_pos _
  have a1 : a≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have c0 : 0<c := by dsimp [c]; positivity
  obtain ⟨L,hL⟩ := exists_nat_gt (max 1 (2/c^2))
  refine ⟨L,?_⟩
  intro l ll
  have lm : max 1 (2/c^2)<(l:ℝ) := hL.trans_le (by exact_mod_cast ll)
  have l1 : 1<(l:ℝ) := (le_max_left _ _).trans_lt lm
  have l0 : 0<(l:ℝ) := by linarith
  have hc : 2/c^2<(l:ℝ) := (le_max_right _ _).trans_lt lm
  have hc' : 2<(l:ℝ)*c^2 := (div_lt_iff₀ (sq_pos_of_pos c0)).mp hc
  have hc'' : (l:ℝ)+1<(c*l)^2 := by
    nlinarith [mul_lt_mul_of_pos_left hc' l0]
  have r0 : 0<Real.sqrt ((l:ℝ)+1) := Real.sqrt_pos.mpr (by linarith)
  have r : Real.sqrt ((l:ℝ)+1)<c*l := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [Real.sq_sqrt (by linarith)]
    exact hc''
  have core : (2:ℝ)/l<a*thresholdBathDamping l (1/2) := by
    rw [threshold_bath_half_formula l l0,←mul_div_assoc]
    apply (div_lt_div_iff₀ l0 r0).mpr
    dsimp [c] at r
    linarith
  have u : a*((1-thresholdBathDamping l (1/2))/l)≤1/l := by
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ l0.le
    have h : 0≤thresholdBathDamping l (1/2) := Real.exp_nonneg _
    nlinarith [mul_nonneg a0.le h]
  have v : (1-a)/(b+l)≤1/l := by
    apply (div_le_div_iff₀ (by linarith) l0).mpr
    nlinarith [mul_nonneg a0.le l0.le]
  change a*(-thresholdBathDamping l (1/2)+(1-thresholdBathDamping l (1/2))/l)+(1-a)/(b+l)<0
  rw [mul_add,mul_neg]
  have tw : (2:ℝ)/l=1/l+1/l := by ring
  rw [tw] at core
  linarith only [core,u,v]

#print axioms threshold_bath_half_negative
end
end LeanSuite.PPTSlot
