import Suite.PrattV14FourierEnergy

namespace Pratt
open scoped BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 650000

theorem sum_complex_pow_as_product_choice {A : Type*} [Fintype A] (k : ℕ) (f : A→ℂ) :
    ((∑ a,f a)^k) = ∑ u : Fin k→A, ∏ i,f (u i) := by
  rw [← Fintype.prod_sum,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- Exact complex algebra underlying the high-moment expansion:
    2k powers of the norm split into k unbarred and k conjugated atoms. -/
theorem even_complex_moment_expand {A : Type*} [Fintype A] (k : ℕ) (f : A→ℂ) :
    ((‖∑ a,f a‖^(2*k):ℝ):ℂ) =
      (∑ u : Fin k→A, ∏ i,f (u i))*(∑ v : Fin k→A,∏ i,conj (f (v i))) := by
  have Hnorm : ((‖∑ a,f a‖^2:ℝ):ℂ) = (∑ a,f a)*conj (∑ a,f a) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [pow_mul,Complex.ofReal_pow,Hnorm,mul_pow,map_sum,
    sum_complex_pow_as_product_choice k f,sum_complex_pow_as_product_choice k (fun i=>conj (f i))]

/-- Averaging the expanded moment factors all coefficients out of the
    interval sum, where only the character products remain. No
    cancellation, triangle inequality, or randomization is assumed. -/
theorem average_even_complex_moment_expand {A Q : Type*} [Fintype A]
    (S : Finset Q) (k : ℕ) (c : A→ℂ) (ψ : A→Q→ℂ) :
    (∑ q∈S, ((‖∑ a,c a*ψ a q‖^(2*k):ℝ):ℂ)) =
      ∑ u : Fin k→A,∑ v : Fin k→A,
        ((∏ i,c (u i))*(∏ i,conj (c (v i)))) *
          (∑ q∈S,(∏ i,ψ (u i) q)*(∏ i,conj (ψ (v i) q))) := by
  have HE (q : Q) :
      ((‖∑ a,c a*ψ a q‖^(2*k):ℝ):ℂ) =
        ∑ u : Fin k→A,∑ v : Fin k→A,
          ((∏ i,c (u i))*(∏ i,conj (c (v i)))) *
            ((∏ i,ψ (u i) q)*(∏ i,conj (ψ (v i) q))) := by
    rw [even_complex_moment_expand,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    simp only [map_mul (starRingEnd ℂ),Finset.prod_mul_distrib]
    ring
  simp_rw [HE]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.mul_sum]

#print axioms even_complex_moment_expand
#print axioms average_even_complex_moment_expand
end
end Pratt
