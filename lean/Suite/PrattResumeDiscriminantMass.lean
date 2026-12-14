import Suite.PrattResumePathCoefficients
import Suite.Pratt

namespace Pratt
open scoped BigOperators
noncomputable section

/-- Large prime factors of the actual form discriminant have small reciprocal
    mass, with the sharper explicit log Δ/(Z log Z) factor. -/
theorem pratt_discriminant_large_factor_mass (D : ℕ) (hD : 0<D)
    (S : Finset ℕ) (Z : ℝ) (hZ : 1<Z)
    (hS : S ⊆ D.primeFactors) (hz : ∀ p ∈ S,Z≤(p:ℝ)) :
    (∑ p ∈ S,1/(p:ℝ)) ≤ Real.log (D:ℝ)/(Z*Real.log Z) := by
  have hZp : 0<Z := by linarith
  have hLogZ : 0<Real.log Z := Real.log_pos hZ
  have hp (p : ℕ) (hm : p ∈ S) : 0<(p:ℝ) := hZp.trans_le (hz p hm)
  have hPD : (∏ p ∈ S,p)∣D :=
    (Finset.prod_dvd_prod_of_subset S D.primeFactors _ hS).trans (Nat.prod_primeFactors_dvd D)
  have hProd : (∏ p ∈ S,(p:ℝ))≤(D:ℝ) := by
    rw [←Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hD hPD
  have hSum : ((S.card:ℝ)*Real.log Z)≤Real.log (D:ℝ) := by
    calc
      _ = ∑ p ∈ S,Real.log Z := by simp
      _ ≤ ∑ p ∈ S,Real.log (p:ℝ) := Finset.sum_le_sum
        (fun p hx => Real.log_le_log hZp (hz p hx))
      _ = Real.log (∏ p ∈ S,(p:ℝ)) := (Real.log_prod _ _ (fun p hm=>(hp p hm).ne')).symm
      _ ≤ _ := Real.log_le_log (Finset.prod_pos hp) hProd
  calc
    _ ≤ ∑ p ∈ S,1/Z := Finset.sum_le_sum
      (fun p hx=>div_le_div_of_nonneg_left zero_le_one hZp (hz p hx))
    _ = (S.card:ℝ)/Z := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply (div_le_div_iff₀ hZp (mul_pos hZp hLogZ)).mpr
      have H := mul_le_mul_of_nonneg_right hSum hZp.le
      nlinarith

#print axioms pratt_discriminant_large_factor_mass
end
end Pratt
