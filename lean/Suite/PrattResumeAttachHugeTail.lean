import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

namespace Pratt
open Filter
open scoped BigOperators
noncomputable section

/-- Rigorous uniform finite tail for the very-large dyads in the original
    attachment estimate. v is literally the log of the dyadic scale,
    i*log 2, not the index i alone. -/
theorem pratt_attach_huge_log_tail (ε : ℝ) (hε : 0<ε) :
    ∃ N : ℕ, ∀ J : Finset ℕ, (∀ i∈J,N ≤ i) →
      ∑ i∈J,(Real.log ((i:ℝ)*Real.log 2))^5/(((i:ℝ)*Real.log 2)^2) < ε := by
  classical
  let c := Real.log 2
  have hc : 0<c := Real.log_pos (by norm_num)
  let v (i : ℕ) := (i:ℝ)*c
  have hv : Tendsto v atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hc
  have hu : ∀ᶠ x : ℝ in atTop, (Real.log x)^5≤x^(1/2:ℝ) := by
    have H := (isLittleO_log_rpow_rpow_atTop (s:=1/2) 5 (by norm_num)).bound
      (show (0:ℝ)<1 by norm_num)
    filter_upwards [H,eventually_ge_atTop (1:ℝ)] with x hx hx'
    have hlog : 0≤Real.log x := Real.log_nonneg hx'
    have hx0 : 0≤x := zero_le_one.trans hx'
    rw [one_mul,Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      show Real.log x^(5:ℝ)=Real.log x^5 by exact Real.rpow_natCast (Real.log x) 5] at hx
    exact hx
  let g (i : ℕ) := ((i:ℝ)^(3/2:ℝ))⁻¹
  have hg : Summable g := Real.summable_nat_rpow_inv.mpr (by norm_num)
  let C := (c^(3/2:ℝ))⁻¹
  have hC : 0<C := by unfold C; positivity
  obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp hg (ε/C) (div_pos hε hC)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hv.eventually hu)
  obtain ⟨M',hM'⟩ := eventually_atTop.mp (hv.eventually (eventually_ge_atTop (1:ℝ)))
  let N := max (max M M') (S.sup id+1)
  refine ⟨N,fun J hJ => ?_⟩
  have Hd : Disjoint J S := Finset.disjoint_left.mpr fun i hi hi' => by
    have H : i ≤ S.sup id := Finset.le_sup (f:=id) hi'
    have H' := hJ i hi
    unfold N at H'
    omega
  have Hsum : ∑ i∈J,g i<ε/C := (le_abs_self _).trans_lt (hS J Hd)
  have H (i : ℕ) (hi : i∈J) : Real.log (v i)^5/(v i)^2≤C*g i := by
    have hI : N ≤ i := hJ i hi
    have hGe : 1≤v i := hM' _ ((le_max_right M M').trans ((le_max_left _ _).trans hI))
    have hV : 0<v i := by linarith
    calc
      _ ≤ (v i)^(1/2:ℝ)/(v i)^2 := div_le_div_of_nonneg_right
        (hM _ ((le_max_left M M').trans ((le_max_left _ _).trans hI))) (by positivity)
      _ = ((v i)^(3/2:ℝ))⁻¹ := by
        rw [← Real.rpow_natCast (v i) 2,← Real.rpow_sub hV,
          show (1/2:ℝ)-(2:ℕ)=-(3/2:ℝ) by norm_num,Real.rpow_neg hV.le]
      _ = C*g i := by
        unfold C g v
        rw [Real.mul_rpow (by positivity) hc.le,mul_inv_rev]
  calc
    _ ≤ ∑ i∈J,C*g i := Finset.sum_le_sum H
    _ = C*(∑ i∈J,g i) := by rw [Finset.mul_sum]
    _ < ε := (lt_div_iff₀' hC).mp Hsum

#print axioms pratt_attach_huge_log_tail
end
end Pratt
