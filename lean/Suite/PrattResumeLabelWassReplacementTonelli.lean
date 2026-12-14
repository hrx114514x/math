import Suite.PrattResumeLabelWassReplacementCosts
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

namespace Pratt
open MeasureTheory Set Filter
open scoped BigOperators Classical Interval ENNReal
noncomputable section
set_option maxHeartbeats 2900000

def prattLabelWassReplacementKernel (E : ℕ→ℝ) (q r : ℕ) (s : ℝ) : ℝ :=
  if r.Prime ∧ q∈children r then
    (Ioo (Real.log (q:ℝ)) (Real.log (r:ℝ))).indicator
      (fun t=>E r*(Real.log (q:ℝ)/t)) s
  else 0

theorem pratt_label_wass_replacement_kernel_nonneg (E : ℕ→ℝ) (hE : ∀ r,0≤E r)
    (q r : ℕ) (s : ℝ) : 0≤prattLabelWassReplacementKernel E q r s := by
  unfold prattLabelWassReplacementKernel
  split
  · apply Set.indicator_nonneg
    intro t ht
    exact mul_nonneg (hE _) (div_nonneg (Real.log_natCast_nonneg _) ((Real.log_natCast_nonneg _).trans ht.1.le))
  · exact le_rfl

theorem pratt_label_wass_replacement_kernel_integrable (E : ℕ→ℝ) (q r : ℕ) :
    Integrable (prattLabelWassReplacementKernel E q r) := by
  classical
  by_cases h : r.Prime ∧ q∈children r
  · let l := Real.log (q:ℝ)
    let L := Real.log (r:ℝ)
    have hq := child_prime h.2
    have hl : 0<l := Real.log_pos (by exact_mod_cast hq.one_lt)
    have hlL : l≤L := Real.log_le_log (by exact_mod_cast hq.pos) (by exact_mod_cast (child_lt h.2).le)
    have hC : ContinuousOn (fun s : ℝ=>E r*(l/s)) (uIcc l L) :=
      continuousOn_const.mul (continuousOn_const.div continuousOn_id
        (fun s hs=>(hl.trans_le ((uIcc_of_le hlL ▸ hs).1)).ne'))
    unfold prattLabelWassReplacementKernel
    simp only [if_pos h]
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioo
    have hI : IntervalIntegrable (fun s : ℝ=>E r*(l/s)) volume l L := hC.intervalIntegrable
    have H := (intervalIntegrable_iff_integrableOn_Ioc_of_le hlL).mp hI
    exact H.mono_set Ioo_subset_Ioc_self
  · rw [show prattLabelWassReplacementKernel E q r=(fun _ : ℝ=>(0:ℝ)) from
      funext (fun _=>if_neg h)]
    exact integrable_zero _ _ _

theorem pratt_label_wass_replacement_kernel_exact (E : ℕ→ℝ) (q r : ℕ) :
    (∫ s,prattLabelWassReplacementKernel E q r s) =
      if r.Prime ∧ q∈children r then
        E r*(Real.log (q:ℝ)*Real.log (Real.log (r:ℝ)/Real.log (q:ℝ))) else 0 := by
  by_cases h : r.Prime ∧ q∈children r
  · let l := Real.log (q:ℝ)
    let L := Real.log (r:ℝ)
    have hq := child_prime h.2
    have hl : 0<l := Real.log_pos (by exact_mod_cast hq.one_lt)
    have hlL : l≤L := Real.log_le_log (by exact_mod_cast hq.pos) (by exact_mod_cast (child_lt h.2).le)
    simp only [prattLabelWassReplacementKernel,if_pos h]
    change (∫ s,(Ioo l L).indicator (fun t : ℝ=>E r*(l/t)) s)=E r*(l*Real.log (L/l))
    rw [integral_indicator measurableSet_Ioo,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hlL]
    simp only [div_eq_mul_inv,intervalIntegral.integral_const_mul]
    rw [integral_inv (by rw [uIcc_of_le hlL]; exact fun h=>not_le_of_gt hl h.1),←div_eq_mul_inv]
  · simp [prattLabelWassReplacementKernel,h]

theorem pratt_label_wass_replacement_kernel_tonelli (E : ℕ→ℝ) (hE : ∀ r,0≤E r)
    (hS : Summable (fun r=>E r*prattLabelLogParentSpan r)) :
    (∑' q,∫⁻ s,∑' r,ENNReal.ofReal (prattLabelWassReplacementKernel E q r s)) < ⊤ := by
  let a (q r : ℕ) := ∫⁻ s,ENNReal.ofReal (prattLabelWassReplacementKernel E q r s)
  have hA (q r : ℕ) : a q r=ENNReal.ofReal
      (if r.Prime ∧ q∈children r then
        E r*(Real.log (q:ℝ)*Real.log (Real.log (r:ℝ)/Real.log (q:ℝ))) else 0) := by
    unfold a
    rw [←ofReal_integral_eq_lintegral_ofReal (pratt_label_wass_replacement_kernel_integrable E q r)
      (Eventually.of_forall (pratt_label_wass_replacement_kernel_nonneg E hE q r)),
      pratt_label_wass_replacement_kernel_exact]
  have hMeas (q r : ℕ) : AEMeasurable (fun s=>ENNReal.ofReal (prattLabelWassReplacementKernel E q r s)) volume :=
    (pratt_label_wass_replacement_kernel_integrable E q r).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hInt (q : ℕ) : (∫⁻ s,∑' r,ENNReal.ofReal (prattLabelWassReplacementKernel E q r s))=∑' r,a q r :=
    lintegral_tsum (hMeas q)
  simp_rw [hInt]
  rw [ENNReal.tsum_comm]
  have hRow (r : ℕ) : (∑' q,a q r)=
      if r.Prime then ENNReal.ofReal (E r*prattLabelLogParentSpan r) else 0 := by
    by_cases hr : r.Prime
    · rw [if_pos hr]
      have hZero (q : ℕ) (hq : q∉children r) : a q r=0 := by simp [hA,hr,hq]
      rw [tsum_eq_sum hZero]
      simp only [hA,hr,true_and,Finset.sum_congr rfl]
      calc
        _ = ∑ q∈children r,ENNReal.ofReal (E r*(Real.log (q:ℝ)*
            Real.log (Real.log (r:ℝ)/Real.log (q:ℝ)))) := by
            apply Finset.sum_congr rfl
            intro q hq
            simp [hq]
        _ = _ := by
          rw [←ENNReal.ofReal_sum_of_nonneg]
          · rw [←Finset.mul_sum]
            rfl
          · intro q hq
            have hqP := child_prime hq
            have hL : 0<Real.log (q:ℝ) := Real.log_pos (by exact_mod_cast hqP.one_lt)
            have hLR : Real.log (q:ℝ)≤Real.log (r:ℝ) := Real.log_le_log
              (by exact_mod_cast hqP.pos) (by exact_mod_cast (child_lt hq).le)
            exact mul_nonneg (hE _) (mul_nonneg hL.le (Real.log_nonneg
              ((le_div_iff₀ hL).mpr (by simpa using hLR))))
    · rw [if_neg hr]
      simp [hA,hr]
  simp_rw [hRow]
  let f (r : ℕ) := if r.Prime then E r*prattLabelLogParentSpan r else 0
  have hF (r : ℕ) : 0≤f r := by
    unfold f
    split
    · apply mul_nonneg (hE _)
      apply Finset.sum_nonneg
      intro q hq
      have hqP := child_prime hq
      have hL : 0<Real.log (q:ℝ) := Real.log_pos (by exact_mod_cast hqP.one_lt)
      have hLR : Real.log (q:ℝ)≤Real.log (r:ℝ) := Real.log_le_log
        (by exact_mod_cast hqP.pos) (by exact_mod_cast (child_lt hq).le)
      exact mul_nonneg hL.le (Real.log_nonneg ((le_div_iff₀ hL).mpr (by simpa using hLR)))
    · exact le_rfl
  have hsum : Summable f := (hS.abs).of_nonneg_of_le hF (fun r=>by
    unfold f
    split <;> first | exact le_abs_self _ | exact abs_nonneg _)
  have hEq (r : ℕ) : (if r.Prime then ENNReal.ofReal (E r*prattLabelLogParentSpan r) else 0)=
      ENNReal.ofReal (f r) := by unfold f; split <;> simp
  simp_rw [hEq]
  rw [←ENNReal.ofReal_tsum_of_nonneg hF hsum]
  exact ENNReal.ofReal_lt_top

#print axioms pratt_label_wass_replacement_kernel_tonelli
end
end Pratt
