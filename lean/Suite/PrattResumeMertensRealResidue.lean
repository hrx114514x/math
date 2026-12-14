import Suite.PrattResumeMertensAbelPrimeDirichlet
import Suite.PrattResumeMertensTiltCorrection
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace Pratt
open Filter Set MeasureTheory
open scoped Topology BigOperators Classical
noncomputable section

def prattMertensRealZeta (s : ℝ) : ℝ := ∑' n : ℕ,(n:ℝ)^(-(1+s))

/-- The needed one-sided pole estimate, by upper and lower Riemann
sums of the actual decreasing function t^(-1-s). -/
theorem pratt_mertens_real_zeta_integral_bounds (s : ℝ) (hs : 0<s) :
    1/s≤prattMertensRealZeta s ∧ prattMertensRealZeta s≤1+1/s := by
  let v := -(1+s)
  let f (x : ℝ) := x^v
  let g (n : ℕ) := f n
  have v1 : v< -1 := by dsimp [v]; linarith
  have I : (∫ x : ℝ in Ioi 1,f x)=1/s := by
    unfold f
    rw [integral_Ioi_rpow_of_lt v1 (by norm_num : (0:ℝ)<1),
      Real.one_rpow,show v+1= -s by dsimp [v]; ring,neg_div_neg_eq]
  have S : Summable g := by
    have H := Real.summable_nat_rpow_inv.mpr (by linarith : 1<1+s)
    simpa only [g,f,v,Real.rpow_neg (Nat.cast_nonneg _)] using H
  have S1 : Summable (fun n : ℕ=>g (n+1)) := (summable_nat_add_iff 1).mpr S
  have S2 : Summable (fun n : ℕ=>g ((n+1)+1)) := (summable_nat_add_iff 1).mpr S1
  have e0 : g 0=0 := by
    simp only [g,f,Nat.cast_zero,Real.zero_rpow (show v≠0 by linarith)]
  have e1 : g 1=1 := by simp only [g,f,Nat.cast_one,Real.one_rpow]
  have sum1 : (∑' n : ℕ,g (n+1))=prattMertensRealZeta s := by
    change (∑' n : ℕ,g (n+1))=∑' n : ℕ,g n
    rw [S.tsum_eq_zero_add,e0,zero_add]
  have sum2 : prattMertensRealZeta s=1+∑' n : ℕ,g ((n+1)+1) := by
    rw [←sum1,S1.tsum_eq_zero_add]
    simpa only [zero_add,e1]
  have END : Tendsto (fun n : ℕ=>1+(n:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have intT := intervalIntegral_tendsto_integral_Ioi (b:=fun n : ℕ=>1+(n:ℝ))
    1 (integrableOn_Ioi_rpow_of_lt v1 (by norm_num : (0:ℝ)<1)) END
  change Tendsto (fun n : ℕ=>intervalIntegral f 1 (1+(n:ℝ)) volume) atTop
    (𝓝 (∫ x in Ioi 1,f x)) at intT
  rw [I] at intT
  have mono (n : ℕ) : AntitoneOn f (Icc 1 (1+(n:ℝ))) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_exponent_nonpos (zero_lt_one.trans_le hx.1) hxy (by linarith)
  have U1 := S1.hasSum.tendsto_sum_nat
  rw [sum1] at U1
  have H1 : 1/s≤prattMertensRealZeta s := by
    apply le_of_tendsto_of_tendsto' intT U1
    intro n
    simpa only [g,Nat.cast_add,Nat.cast_one,add_comm] using (mono n).integral_le_sum
  have H2 : (∑' n : ℕ,g ((n+1)+1))≤1/s := by
    apply le_of_tendsto_of_tendsto' S2.hasSum.tendsto_sum_nat intT
    intro n
    simpa only [g,Nat.cast_add,Nat.cast_one,add_comm] using (mono n).sum_le_integral
  exact ⟨H1,sum2.le.trans (add_le_add_left H2 1)⟩

theorem pratt_mertens_real_zeta_residue :
    Tendsto (fun s : ℝ=>s*prattMertensRealZeta s) (𝓝[>] 0) (𝓝 1) := by
  have T : Tendsto (fun s : ℝ=>1+s) (𝓝[>] 0) (𝓝 1) := by
    have H : Tendsto (fun s : ℝ=>1+s) (𝓝 0) (𝓝 (1+(0:ℝ))) :=
      (continuousAt_const.add continuousAt_id : ContinuousAt (fun s : ℝ=>1+s) 0).tendsto
    simpa only [add_zero] using H.mono_left nhdsWithin_le_nhds
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds T
  · filter_upwards [eventually_mem_nhdsWithin] with s hs
    change 0<s at hs
    have H := mul_le_mul_of_nonneg_left (pratt_mertens_real_zeta_integral_bounds s hs).1 hs.le
    rw [one_div,mul_inv_cancel₀ hs.ne'] at H
    exact H
  · filter_upwards [eventually_mem_nhdsWithin] with s hs
    change 0<s at hs
    have H := mul_le_mul_of_nonneg_left (pratt_mertens_real_zeta_integral_bounds s hs).2 hs.le
    rw [mul_add,mul_one,one_div,mul_inv_cancel₀ hs.ne'] at H
    simpa only [add_comm] using H

#print axioms pratt_mertens_real_zeta_integral_bounds
#print axioms pratt_mertens_real_zeta_residue
end
end Pratt
