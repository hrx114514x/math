import Suite.FKSSamplingPriceCuts
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace FKS
open MeasureTheory Set

private theorem integral_positive_rpow_scaled {a b q k : ℝ}
    (ha : 0<a) (hab : a≤b) (hq : q≠0) :
    (∫ t in a..b,k*t^(q-1)) = k/q*(b^q-a^q) := by
  have hPos (x : ℝ) (hx : x∈uIcc a b) : 0<x := by
    rw [uIcc_of_le hab] at hx
    exact ha.trans_le hx.1
  have HD (x : ℝ) (hx : x∈uIcc a b) :
      HasDerivAt (fun t : ℝ=>k/q*t^q) (k*x^(q-1)) x := by
    have hh := (Real.hasDerivAt_rpow_const (x:=x) (p:=q)
      (Or.inl (hPos x hx).ne')).const_mul (k/q)
    convert hh using 1
    field_simp <;> ring
  have hI : IntervalIntegrable (fun x : ℝ=>k*x^(q-1)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    refine continuousOn_const.mul ?_
    intro t ht
    exact (Real.hasDerivAt_rpow_const (x:=t) (p:=q-1)
      (Or.inl (hPos t ht).ne')).continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt HD hI]
  ring

/-- The genuine interval integral of the (already price-normalized)
high/low contribution of a pair of prices. -/
theorem high_low_price_interval_integral {a b p : ℝ} (hb : 0<b) (hba : b≤a)
    (hp : p<1) :
    (∫ t in b..a,b*p*t^(p-2)) = p/(1-p)*b^p*(1-(b/a)^(1-p)) := by
  have ha : 0<a := hb.trans_le hba
  have hq : 0<1-p := by linarith
  have HP : p-2 = (p-1)-1 := by ring
  rw [HP, integral_positive_rpow_scaled hb hba (by linarith : p-1≠0)]
  have hbP : b^p = b/b^(1-p) := by
    calc
      b^p = b^(1-(1-p)) := by congr 1 <;> ring
      _ = b/b^(1-p) := by rw [Real.rpow_sub hb,Real.rpow_one]
  rw [show p-1 = -(1-p) by ring,Real.rpow_neg ha.le,Real.rpow_neg hb.le,
    hbP,Real.div_rpow hb.le ha.le]
  have aux (q P A B C : ℝ) (hq' : q≠0) (hA : A≠0) (hB : B≠0) :
      C*P/(-q)*(A⁻¹-B⁻¹)=P/q*(C/B)*(1-B/A) := by
    field_simp [hq',hA,hB] <;> ring
  exact aux (1-p) p (a^(1-p)) (b^(1-p)) b hq.ne'
    (Real.rpow_pos_of_pos ha _).ne' (Real.rpow_pos_of_pos hb _).ne'

theorem high_low_price_interval_bound {a b p : ℝ}
    (hb : 0<b) (hba : b≤a) (hp : 0≤p) (hp' : p≤1/2) :
    (∫ t in b..a,b*p*t^(p-2)) ≤ 2*p*b^p*((a-b)/a) := by
  rw [high_low_price_interval_integral hb hba (by linarith)]
  exact price_tail_coefficient_bound hb hba hp hp'

#print axioms high_low_price_interval_bound
end FKS
