import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic
namespace Pratt
open Filter MeasureTheory Set Topology
open scoped Classical BigOperators Interval
noncomputable section
set_option maxHeartbeats 1800000

theorem pratt_label_small_entropy_weighted_integral {α : Type*} (A : Finset α)
    (w l : α→ℝ) (a v u C : ℝ) (ha : 0<a) (hav : a≤v) (hvu : v≤u) (hC : 0≤C)
    (hL : ∀ q∈A,a≤l q ∧ l q≤v)
    (hM : ∀ s∈Icc a v,(∑ q∈A.filter (fun q=>l q≤s),w q)≤C*s) :
    (∑ q∈A,w q*Real.log (u/l q))≤C*v*(1+Real.log (u/v)) := by
  have hv : 0<v := ha.trans_le hav
  have hu : 0<u := hv.trans_le hvu
  let K (q : α) (s : ℝ) := w q*((Ici (l q)).indicator (fun z : ℝ=>z⁻¹) s)
  have hBase : IntervalIntegrable (fun z : ℝ=>z⁻¹) volume a v := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hav]
    exact continuousOn_id.inv₀ (fun s hs=>(ha.trans_le hs.1).ne')
  have hKI (q : α) : IntervalIntegrable (K q) volume a v := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hav]
    exact (hBase.1.indicator measurableSet_Ici).const_mul _
  have hK (q : α) (hq : q∈A) :
      (∫ s in a..v,K q s)=w q*Real.log (v/l q) := by
    obtain ⟨hl,hl'⟩:=hL q hq
    unfold K
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hav,
      ←MeasureTheory.integral_Icc_eq_integral_Ioc,MeasureTheory.integral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici]
    have he : Ici (l q)∩Icc a v=Icc (l q) v := by
      ext x
      simp only [mem_inter_iff,mem_Ici,mem_Icc]
      constructor
      · exact fun h=>⟨h.1,h.2.2⟩
      · exact fun h=>⟨h.1,hl.trans h.1,h.2⟩
    rw [he,MeasureTheory.integral_Icc_eq_integral_Ioc,
      ←intervalIntegral.integral_of_le hl',integral_inv_of_pos (ha.trans_le hl) hv]
  have hTotal :
      (∫ s in a..v,∑ q∈A,K q s)≤C*(v-a) := by
    have hConst : C*(v-a)=(∫ _ : ℝ in a..v,C) := by
      rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]
    rw [hConst]
    have hSum : IntervalIntegrable (fun s=>∑ q∈A,K q s) volume a v := by
      have he : (∑ q∈A,K q)=(fun s=>∑ q∈A,K q s) := by
        funext s
        exact Finset.sum_apply _ _ _
      rw [←he]
      exact IntervalIntegrable.sum A (fun q _=>hKI q)
    apply intervalIntegral.integral_mono_on hav hSum intervalIntegrable_const
    intro s hs
    have hS : 0<s := ha.trans_le hs.1
    have he : (∑ q∈A,K q s)=(∑ q∈A.filter (fun q=>l q≤s),w q)*s⁻¹ := by
      unfold K
      rw [Finset.sum_mul,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q _
      by_cases hq : l q≤s <;> simp [hq,Set.indicator_of_mem,Set.indicator_of_not_mem]
    rw [he]
    exact (mul_le_mul_of_nonneg_right (hM s hs) (inv_nonneg.mpr hS.le)).trans_eq (by field_simp)
  have hBase' : (∑ q∈A,w q)≤C*v := by
    have h := hM v ⟨hav,le_rfl⟩
    have he : A.filter (fun q=>l q≤v)=A := Finset.filter_eq_self.mpr (fun q hq=>(hL q hq).2)
    simpa only [he] using h
  have hLog : 0≤Real.log (u/v) := Real.log_nonneg ((le_div_iff₀ hv).mpr (by simpa using hvu))
  have hS : (∑ q∈A,w q*Real.log (v/l q))≤C*(v-a) := by
    rw [intervalIntegral.integral_finset_sum (fun q _=>hKI q)] at hTotal
    exact (show (∑ q∈A,w q*Real.log (v/l q))=∑ q∈A,∫ s in a..v,K q s from
      Finset.sum_congr rfl (fun q hq=>(hK q hq).symm)).trans_le hTotal
  calc
    _ = (∑ q∈A,w q)*Real.log (u/v)+∑ q∈A,w q*Real.log (v/l q) := by
      rw [Finset.sum_mul,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro q hq
      have hl : 0<l q := ha.trans_le (hL q hq).1
      rw [←mul_add,←Real.log_mul (div_ne_zero hu.ne' hv.ne') (div_ne_zero hv.ne' hl.ne')]
      congr 2
      field_simp [hv.ne']
    _ ≤ C*v*Real.log (u/v)+C*(v-a) := add_le_add (mul_le_mul_of_nonneg_right hBase' hLog) hS
    _ ≤ _ := by nlinarith only [mul_nonneg hC ha.le]

#print axioms pratt_label_small_entropy_weighted_integral
end
end Pratt
