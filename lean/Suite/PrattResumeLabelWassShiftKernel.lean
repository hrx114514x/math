import Suite.PrattResumeLabelWassReplacementCosts
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace Pratt
open MeasureTheory Set Filter
open scoped BigOperators Classical ENNReal
noncomputable section

def prattLabelWassShiftKernel (c : ℕ→ℝ) (q : ℕ) (s : ℝ) : ℝ :=
  if q.Prime then
    (Ioi (Real.log (q:ℝ))).indicator
      (fun t=>((Real.log (q:ℝ))/t)^2*|c q-prattLabelShiftedRootModel q|) s
  else 0

theorem pratt_label_wass_shift_kernel_nonneg (c : ℕ→ℝ) (q : ℕ) (s : ℝ) :
    0≤prattLabelWassShiftKernel c q s := by
  unfold prattLabelWassShiftKernel
  split
  · by_cases hs : s∈Ioi (Real.log (q:ℝ))
    · rw [indicator_of_mem hs]
      exact mul_nonneg (sq_nonneg _) (abs_nonneg _)
    · rw [indicator_of_not_mem hs]
  · exact le_rfl

theorem pratt_label_wass_shift_kernel_integrable (c : ℕ→ℝ) (q : ℕ) :
    Integrable (prattLabelWassShiftKernel c q) := by
  by_cases hq : q.Prime
  · let L := Real.log (q:ℝ)
    have hL : 0<L := Real.log_pos (by exact_mod_cast hq.one_lt)
    have hG : IntegrableOn (fun s : ℝ=>(L^2*|c q-prattLabelShiftedRootModel q|)*s^(-2:ℝ))
        (Ioi L) := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hL).const_mul _
    have hEq (s : ℝ) (hs : s∈Ioi L) : (L^2*|c q-prattLabelShiftedRootModel q|)*s^(-2:ℝ)=
        (L/s)^2*|c q-prattLabelShiftedRootModel q| := by
      have H : 0<s := hL.trans hs
      rw [Real.rpow_neg H.le,show s^(2:ℝ)=s^2 by norm_num]
      ring
    have HI := hG.congr_fun hEq measurableSet_Ioi
    have H := HI.integrable_indicator measurableSet_Ioi
    rw [show prattLabelWassShiftKernel c q=(Ioi L).indicator
      (fun s : ℝ=>(L/s)^2*|c q-prattLabelShiftedRootModel q|) from funext (fun _=>if_pos hq)]
    exact H
  · rw [show prattLabelWassShiftKernel c q=(fun _ : ℝ=>(0:ℝ)) from funext (fun _=>if_neg hq)]
    exact integrable_zero _ _ _

theorem pratt_label_wass_shift_kernel_exact (c : ℕ→ℝ) (q : ℕ) :
    (∫ s,prattLabelWassShiftKernel c q s) =
      if q.Prime then Real.log (q:ℝ)*|c q-prattLabelShiftedRootModel q| else 0 := by
  by_cases hq : q.Prime
  · let L := Real.log (q:ℝ)
    have hL : 0<L := Real.log_pos (by exact_mod_cast hq.one_lt)
    simp only [prattLabelWassShiftKernel,if_pos hq]
    rw [integral_indicator measurableSet_Ioi]
    change (∫ s in Ioi L,(L/s)^2*|c q-prattLabelShiftedRootModel q|)=_
    have hEq (s : ℝ) (hs : s∈Ioi L) : (L/s)^2*|c q-prattLabelShiftedRootModel q|=
        (L^2*|c q-prattLabelShiftedRootModel q|)*s^(-2:ℝ) := by
      have H : 0<s := hL.trans hs
      rw [Real.rpow_neg H.le,show s^(2:ℝ)=s^2 by norm_num]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hEq,integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hL]
    norm_num
    rw [Real.rpow_neg hL.le,Real.rpow_one]
    field_simp [hL.ne']
    change L^2*|c q-prattLabelShiftedRootModel q|=L*|c q-prattLabelShiftedRootModel q| *L
    ring
  · rw [if_neg hq,show prattLabelWassShiftKernel c q=(fun _ : ℝ=>(0:ℝ)) from funext (fun _=>if_neg hq)]
    simp

#print axioms pratt_label_wass_shift_kernel_exact
#print axioms pratt_label_wass_shift_kernel_integrable
end
end Pratt
