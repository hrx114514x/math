import Suite.PrattResumeTwoStepDensity

namespace Pratt
open scoped BigOperators
noncomputable section

theorem pratt_totient_ratio_euler (m : ℕ) (hm : 0<m) :
    (m:ℝ)/(m.totient:ℝ) =
      ∏ p ∈ m.primeFactors, (1+1/((p:ℝ)-1)) := by
  have H : (m.totient:ℝ) = (m:ℝ) * ∏ p ∈ m.primeFactors,((1:ℝ)-(p:ℝ)⁻¹) := by
    have HC := congrArg (Rat.castHom ℝ) (Nat.totient_eq_mul_prod_factors m)
    simpa only [map_mul,map_prod,map_sub,map_one,map_inv₀,map_natCast] using HC
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have Hprod : (∏ p ∈ m.primeFactors,((1:ℝ)-(p:ℝ)⁻¹)) =
      (m.totient:ℝ)/(m:ℝ) := by
    exact (eq_div_iff hmR.ne').mpr (by simpa only [mul_comm] using H.symm)
  rw [← inv_div,←Hprod,←Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp2 : (2:ℝ)≤p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  field_simp [show (p:ℝ)≠0 by linarith,show (p:ℝ)-1≠0 by linarith] <;> ring

theorem pratt_totient_reciprocal_expansion (m : ℕ) (hm : 0<m) :
    1/(m.totient:ℝ) =
      (∑ S ∈ m.primeFactors.powerset, ∏ p ∈ S,1/((p:ℝ)-1))/(m:ℝ) := by
  rw [← Finset.prod_one_add,← pratt_totient_ratio_euler m hm]
  have hR : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  have hφ : (m.totient:ℝ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr hm).ne'
  field_simp [hR,hφ]

#print axioms pratt_totient_ratio_euler
#print axioms pratt_totient_reciprocal_expansion
end
end Pratt
