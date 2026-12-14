import Suite.PrattResumeLabelDepthPrimitive
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
namespace Pratt
open MeasureTheory Set
open scoped BigOperators Classical Interval
noncomputable section
set_option maxHeartbeats 2300000

/-- Exact finite Stieltjes-to-Lebesgue identity for a complex power kernel
and the manuscript's actual weighted prime prefix. -/
theorem pratt_label_depth_abel_power (F : ℕ→ℂ) (u : ℝ) (hu : 0<u)
    (z : ℂ) (hz : 0<z.re) :
    (∑ q∈prattLabelExpPrimeCut u,F q/(((q:ℝ):ℂ)-1)*
      ((u-Real.log (q:ℝ):ℝ):ℂ)^z) =
      z*(∫ t in (0:ℝ)..u,(t:ℂ)^(z-1)*prattLabelDepthModel F (u-t)) := by
  let P := prattLabelExpPrimeCut u
  let Z (q : ℕ) := F q/(((q:ℝ):ℂ)-1)
  let V (q : ℕ) (t : ℝ) : ℂ := (Iic (u-Real.log (q:ℝ))).indicator (fun s=>(s:ℂ)^(z-1)*Z q) t
  have hz' : -1<(z-1).re := by simp only [Complex.sub_re,Complex.one_re]; linarith
  have hz₀ : z≠0 := by intro h; rw [h,Complex.zero_re] at hz; exact (lt_irrefl _ hz)
  have hKernel : IntegrableOn (fun t : ℝ=>(t:ℂ)^(z-1)) (Ioc (0:ℝ) u) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegral.integrableOn_Ioo_cpow_iff hu).mpr hz'
  have hMem (q : ℕ) (hq : q.Prime) (v : ℝ) :
      q∈prattLabelExpPrimeCut v↔Real.log (q:ℝ)≤v := by
    have hq₀ : 0<(q:ℝ) := by exact_mod_cast hq.pos
    simp only [prattLabelExpPrimeCut,Finset.mem_filter,Finset.mem_Icc,hq,
      show 1≤q from hq.pos,true_and,and_true,Nat.le_floor_iff (Real.exp_pos _).le]
    exact ⟨fun H=>Real.exp_le_exp.mp ((Real.exp_log hq₀).le.trans H),
      fun H=>(Real.exp_log hq₀).symm.le.trans (Real.exp_le_exp.mpr H)⟩
  have hI (q : ℕ) (hq : q∈P) : IntervalIntegrable (V q) volume 0 u := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le).mpr
    exact (hKernel.mul_const (Z q)).indicator measurableSet_Iic
  have hEq (t : ℝ) (ht : t∈uIcc 0 u) :
      (t:ℂ)^(z-1)*prattLabelDepthModel F (u-t)=∑ q∈P,V q t := by
    unfold prattLabelDepthModel
    rw [Finset.mul_sum]
    let S := prattLabelExpPrimeCut (u-t)
    have hs : S⊆P := by
      have ht₀ : 0≤t := (uIcc_of_le hu.le ▸ ht).1
      intro q hq
      have hp := (Finset.mem_filter.mp hq).2
      exact (hMem q hp _).mpr ((hMem q hp _).mp hq |>.trans (by linarith))
    have hS : S=P.filter (fun q:ℕ=>t≤u-Real.log (q:ℝ)) := by
      ext q
      constructor
      · intro h
        have hp := (Finset.mem_filter.mp h).2
        exact Finset.mem_filter.mpr ⟨hs h,by linarith [(hMem q hp _).mp h]⟩
      · intro h
        obtain ⟨hq,h⟩:=Finset.mem_filter.mp h
        exact (hMem q (Finset.mem_filter.mp hq).2 _).mpr (by linarith)
    change (∑ q∈S,(t:ℂ)^(z-1)*Z q)=_
    rw [hS,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q hq
    unfold V
    rfl
  rw [intervalIntegral.integral_congr hEq,intervalIntegral.integral_finset_sum (fun q hq=>hI q hq),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hp := (Finset.mem_filter.mp hq).2
  have hqL : 0≤Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hqU := (hMem q hp u).mp hq
  have hRange : u-Real.log (q:ℝ)∈Icc 0 u := ⟨by linarith,by linarith⟩
  change _=z*(∫ x in (0:ℝ)..u, {x:ℝ | x≤u-Real.log (q:ℝ)}.indicator
    (fun s:ℝ=>(s:ℂ)^(z-1)*Z q) x)
  rw [intervalIntegral.integral_indicator hRange,intervalIntegral.integral_mul_const,
    integral_cpow (Or.inl hz'),sub_add_cancel,Complex.ofReal_zero,Complex.zero_cpow hz₀,sub_zero]
  change Z q*((u-Real.log (q:ℝ):ℝ):ℂ)^z=_
  field_simp [hz₀]
  ring

#print axioms pratt_label_depth_abel_power
end
end Pratt
