import Suite.PrattResumeLabelDepthStickProduct
import Mathlib.Probability.Integration
import Mathlib.Analysis.SpecialFunctions.Integrals
namespace Pratt
open Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators Classical Topology ENNReal Interval
noncomputable section
set_option maxHeartbeats 1450000

theorem pratt_label_independent_product_mean {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : ι→Ω→ℝ)
    (hI : iIndepFun F μ) (hM : ∀ i,Measurable (F i)) (S : Finset ι) :
    (∫ ω,∏ i∈S,F i ω ∂μ)=∏ i∈S,∫ ω,F i ω ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    have he : (∏ j∈S,F j)=(fun ω=>∏ j∈S,F j ω) := by funext ω; rw [Finset.prod_apply]
    have hMeas : Measurable (∏ j∈S,F j) := by rw [he]; exact Finset.measurable_prod S (fun j _=>hM j)
    have H := (hI.indepFun_finset_prod_of_not_mem hM hi).symm.integral_mul
      ((hM i).aestronglyMeasurable) hMeas.aestronglyMeasurable
    rw [he] at H
    change (∫ ω,F i ω*(∏ j∈S,F j ω) ∂μ)=_ at H
    rwa [ih] at H

theorem pratt_label_stick_uniform_power_integrals (k : ℕ) :
    (∫ t : ℝ,t^k ∂prattUnitUniform)=1/((k:ℝ)+1) ∧
    (∫ t : ℝ,(1-t)^k ∂prattUnitUniform)=1/((k:ℝ)+1) := by
  have he (f : ℝ→ℝ) : (∫ t,f t ∂prattUnitUniform)=∫ t in (0:ℝ)..1,f t := by
    unfold prattUnitUniform
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),←integral_Icc_eq_integral_Ioc,
      integral_Icc_eq_integral_Ioo]
  have h : (∫ t : ℝ in (0:ℝ)..1,t^k)=1/((k:ℝ)+1) := by rw [integral_pow]; norm_num
  constructor
  · rw [he,h]
  · rw [he,intervalIntegral.integral_comp_sub_left (fun t : ℝ=>t^k) 1]
    simpa only [sub_self,sub_zero] using h

theorem pratt_label_stick_moments (n k : ℕ) :
    (∫ U, (prattLabelStickResidual U n)^k ∂prattWalkUniformProduct)=(1/((k:ℝ)+1))^n ∧
    (∫ U, (prattLabelStickWeight U n)^k ∂prattWalkUniformProduct)=(1/((k:ℝ)+1))^(n+1) := by
  let w (i : ℕ) (t : ℝ) := if i=n then t^k else (1-t)^k
  let F (i : ℕ) (U : ℕ→ℝ) := w i (U i)
  let r := 1/((k:ℝ)+1)
  have hW (i : ℕ) : Measurable (w i) := by
    unfold w
    split_ifs <;> fun_prop
  have hM (i : ℕ) : Measurable (F i) := (hW i).comp (measurable_pi_apply i)
  have hI : iIndepFun F prattWalkUniformProduct := pratt_label_stick_uniform_independent.comp (fun (i : ℕ) (t : ℝ)=>w i t) hW
  have hF (i : ℕ) : (∫ U,F i U ∂prattWalkUniformProduct)=r := by
    have H := integral_map (μ:=prattWalkUniformProduct) (φ:=fun U : ℕ→ℝ=>U i) (f:=w i)
      (measurable_pi_apply i).aemeasurable (hW i).aestronglyMeasurable
    rw [pratt_walk_uniform_product_eval] at H
    change (∫ t,w i t ∂prattUnitUniform)=(∫ U,F i U ∂prattWalkUniformProduct) at H
    rw [←H]
    unfold w
    split_ifs
    · exact (pratt_label_stick_uniform_power_integrals k).1
    · exact (pratt_label_stick_uniform_power_integrals k).2
  have hR (U : ℕ→ℝ) : (prattLabelStickResidual U n)^k=∏ i∈Finset.range n,F i U := by
    unfold prattLabelStickResidual
    rw [←Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro j hj
    have hJ : j≠n := Nat.ne_of_lt (Finset.mem_range.mp hj)
    simp only [F,w,if_neg hJ]
  have hS (U : ℕ→ℝ) : (prattLabelStickWeight U n)^k=∏ i∈Finset.range (n+1),F i U := by
    rw [Finset.prod_range_succ,←hR,prattLabelStickWeight,mul_pow]
    simp only [F,w,if_pos rfl]
    ring
  have hT (i : ℕ) : (∫ U,∏ j∈Finset.range i,F j U ∂prattWalkUniformProduct)=r^i := by
    rw [pratt_label_independent_product_mean _ F hI hM]
    simp only [hF,Finset.prod_const,Finset.card_range]
  exact ⟨by simp_rw [hR]; exact hT n,by simp_rw [hS]; exact hT (n+1)⟩

#print axioms pratt_label_independent_product_mean
#print axioms pratt_label_stick_moments
end
end Pratt
