import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Pratt
open MeasureTheory Set Real
open scoped BigOperators Interval
noncomputable section
set_option maxHeartbeats 2200000

theorem pratt_label_antitone_power_prefix (δ : ℝ) (hδ : 0≤δ) (hδ' : δ<1) (N : ℕ) :
    (∑ i∈Finset.range N,((i:ℝ)+2)^(-δ))≤(1+(N:ℝ))^(1-δ)/(1-δ) := by
  let f (t : ℝ) := (1+t)^(-δ)
  have hMono : AntitoneOn f (Icc (0:ℝ) (0+(N:ℝ))) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) (by linarith) (neg_nonpos.mpr hδ)
  have HF := hMono.sum_le_integral
  simp only [zero_add,Nat.cast_succ] at HF
  have H' : (∑ i∈Finset.range N,((i:ℝ)+2)^(-δ))≤∫ t in (0:ℝ)..(N:ℝ),f t := by
    have HE : (∑ i∈Finset.range N,((i:ℝ)+2)^(-δ))=∑ i∈Finset.range N,f ((i:ℝ)+1) := by
      apply Finset.sum_congr rfl
      intro i hi
      unfold f
      congr 1
      ring
    rw [HE]
    exact HF
  have hNi : (0:ℝ)≤N := Nat.cast_nonneg _
  have Hc : ContinuousOn f (uIcc (0:ℝ) N) :=
    (continuousOn_const.add continuousOn_id).rpow_const (fun t ht=>Or.inl (by
      have H := (uIcc_of_le hNi ▸ ht).1
      change 1+t≠0
      linarith))
  have HD (t : ℝ) (ht : t∈uIcc (0:ℝ) N) :
      HasDerivAt (fun x : ℝ=>(1+x)^(1-δ)/(1-δ)) (f t) t := by
    have Hp : 0<1+t := by have H := (uIcc_of_le hNi ▸ ht).1; linarith
    have H₁ := (hasDerivAt_rpow_const (p:=1-δ) (Or.inl Hp.ne')).comp t ((hasDerivAt_id t).const_add 1)
    convert H₁.div_const (1-δ) using 1
    simp only [id_eq,Function.comp_apply,mul_one,show (1-δ)-1=-δ by ring]
    unfold f
    exact (mul_div_cancel_left₀ _ (show 1-δ≠0 by linarith)).symm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt HD Hc.intervalIntegrable] at H'
  exact H'.trans (sub_le_self _ (div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith)))

theorem pratt_label_antitone_power_prefix_from_one (δ : ℝ) (hδ : 0≤δ) (hδ' : δ<1) (N : ℕ) :
    (∑ i∈Finset.range N,((i:ℝ)+1)^(-δ))≤(1+(N:ℝ))^(1-δ)*(1+1/(1-δ)) := by
  cases N with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,Nat.cast_zero,add_zero,Real.one_rpow,one_mul]
    exact add_nonneg zero_le_one (one_div_nonneg.mpr (by linarith))
  | succ N =>
    rw [Finset.sum_range_succ']
    have H := pratt_label_antitone_power_prefix δ hδ hδ' N
    have HE (i : ℕ) : (((i+1:ℕ):ℝ)+1)^(-δ)=((i:ℝ)+2)^(-δ) := by
      push_cast
      congr 1
      ring
    simp_rw [HE]
    norm_num only [Nat.cast_zero,zero_add,Real.one_rpow]
    have H₁ : (1+(N:ℝ))^(1-δ)≤(1+((N+1:ℕ):ℝ))^(1-δ) := Real.rpow_le_rpow
      (by positivity) (by push_cast; linarith) (by linarith)
    have H₂ : 1≤(1+((N+1:ℕ):ℝ))^(1-δ) := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1)
        (le_add_of_nonneg_right (Nat.cast_nonneg (N+1))) (by linarith : 0≤1-δ)
    exact (add_le_add (H.trans (div_le_div_of_nonneg_right H₁ (by linarith))) H₂).trans_eq (by ring)

#print axioms pratt_label_antitone_power_prefix_from_one
end
end Pratt
