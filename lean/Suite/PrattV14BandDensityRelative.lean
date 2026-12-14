import Suite.PrattV14BandDensityTail
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000
variable {α : Type*} [DecidableEq α]

/-- Geometric-in-order upper bound for the true truncated-band tail.
    The constant is controlled by the actual total weight, without an
    unstated distribution assumption about the band. -/
theorem truncatedBandDensity_exponential_error (S : Finset α) (w : α→ℝ) (K : ℕ)
    (hw : ∀ x∈S,0≤w x) :
    |truncatedBandDensity S w K - ∏ x∈S,(1-w x)| ≤
      Real.exp (2*(∑ x∈S,w x))/(2:ℝ)^K := by
  let s := ∑ x∈S,w x
  let U := (Finset.range (S.card+1)).filter (fun n=>¬n≤K)
  have hs : 0≤s := Finset.sum_nonneg hw
  apply (truncatedBandDensity_error S w K hw).trans
  change (∑ j∈U,s^j/(j.factorial:ℝ)) ≤ _
  have hPos : 0<(2:ℝ)^K := by positivity
  apply (le_div_iff₀ hPos).mpr
  rw [Finset.sum_mul]
  have HM : (∑ j∈U, (s^j/(j.factorial:ℝ))*(2:ℝ)^K) ≤
      ∑ j∈U,(2*s)^j/(j.factorial:ℝ) := by
    apply Finset.sum_le_sum
    intro j hj
    have HJ : K≤j := by have H := (Finset.mem_filter.mp hj).2;omega
    calc
      _ ≤ (s^j/(j.factorial:ℝ))*(2:ℝ)^j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) HJ) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  apply HM.trans
  have HE := NormedSpace.expSeries_div_hasSum_exp ℝ (2*s)
  change _ ≤ Real.exp (2*s)
  rw [Real.exp_eq_exp_ℝ,← HE.tsum_eq]
  exact HE.summable.sum_le_tsum U (fun _ _ => by positivity)

theorem bandDensity_exponential_lower (S : Finset α) (w : α→ℝ) (b : ℝ)
    (hB : b<1) (hw : ∀ x∈S,0≤w x ∧ w x≤b) :
    Real.exp (-(∑ x∈S,w x)/(1-b)) ≤ ∏ x∈S,(1-w x) := by
  have hb : 0<1-b := sub_pos.mpr hB
  have hp (x : α) (hx : x∈S) : 0<1-w x := sub_pos.mpr ((hw x hx).2.trans_lt hB)
  have hProd : 0<∏ x∈S,(1-w x) := Finset.prod_pos hp
  rw [← Real.log_le_log_iff (Real.exp_pos _) hProd,Real.log_exp,Real.log_prod _ _ (fun x hx=>(hp x hx).ne')]
  have HL (x : α) (hx : x∈S) : -w x/(1-b)≤Real.log (1-w x) := by
    have H := Real.log_le_sub_one_of_pos (inv_pos.mpr (hp x hx))
    rw [Real.log_inv] at H
    have E : (1-w x)⁻¹-1 = w x/(1-w x) := by field_simp [(hp x hx).ne'] <;> ring
    rw [E] at H
    have Hup := div_le_div_of_nonneg_left (hw x hx).1 hb (sub_le_sub_left (hw x hx).2 1)
    have Hneg : -(w x/(1-b)) ≤ Real.log (1-w x) := by linarith only [H,Hup]
    simpa only [neg_div] using Hneg
  have HU := Finset.sum_le_sum HL
  rw [← Finset.sum_div,Finset.sum_neg_distrib] at HU
  exact HU

#print axioms truncatedBandDensity_exponential_error
#print axioms bandDensity_exponential_lower
end
end Pratt
