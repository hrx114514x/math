import Suite.RankV10HomogeneousShift
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open scoped Polynomial BigOperators
namespace PPTRank
set_option maxHeartbeats 2300000

private theorem scale_monomial_explicit {σ : Type*} (s : σ →₀ ℕ) (a : ℂ) :
    scaleAllPolyVars σ ℂ (MvPolynomial.monomial s a) =
      Polynomial.X ^ s.degree * Polynomial.C (MvPolynomial.monomial s a) := by
  classical
  rw [scaleAllPolyVars,MvPolynomial.eval₂Hom_monomial,
    MvPolynomial.monomial_eq, map_mul]
  simp only [RingHom.comp_apply,mul_pow,Finsupp.prod,map_prod,map_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,Finsupp.degree,Finsupp.sum]
  ring

private theorem coefficient_of_scaled_monomial_degree
    {σ : Type*} (a : σ →₀ ℕ) (m : ℕ) (p : MvPolynomial σ ℂ) :
    MvPolynomial.coeff a ((scaleAllPolyVars σ ℂ p).coeff m) =
      if a.degree = m then MvPolynomial.coeff a p else 0 := by
  classical
  have hsum : scaleAllPolyVars σ ℂ p =
      ∑ v ∈ p.support, Polynomial.X^v.degree * Polynomial.C (MvPolynomial.monomial v (p.coeff v)) := by
    calc
      _ = scaleAllPolyVars σ ℂ (∑ v ∈ p.support, MvPolynomial.monomial v (p.coeff v)) :=
        congrArg (scaleAllPolyVars σ ℂ) p.as_sum
      _ = _ := by simp only [map_sum,scale_monomial_explicit]
  rw [hsum,Polynomial.finset_sum_coeff,MvPolynomial.coeff_sum]
  simp only [Polynomial.X_pow_mul_C, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, apply_ite,
    MvPolynomial.coeff_zero, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single a]
  · by_cases he : a.degree = m <;> simp [he]
  · intro v _ hv
    simp [hv,Ne.symm hv]
  · intro ha
    have h := MvPolynomial.not_mem_support_iff.mp ha
    simp [h]

/-- The scale-all-variables condition in the graded syzygy proof is
equivalent to membership in Mathlib's ordinary homogeneous submodule. -/
theorem isHomogeneous_iff_scale_all_variables
    {σ : Type*} (d : ℕ) (p : MvPolynomial σ ℂ) :
    p.IsHomogeneous d ↔ scaleAllPolyVars σ ℂ p = Polynomial.X^d * Polynomial.C p := by
  classical
  constructor
  · intro h
    apply Polynomial.ext
    intro m
    apply MvPolynomial.ext
    intro a
    rw [coefficient_of_scaled_monomial_degree,Polynomial.X_pow_mul_C,Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial]
    by_cases ha : a.degree = d
    · by_cases he : d = m <;> simp [ha,he]
    · have hz := h.coeff_eq_zero ha
      by_cases he : d = m <;> simp [hz,he]
  · intro h
    intro a ha
    change Finsupp.weight (fun _ : σ => 1) a = d
    rw [← Finsupp.degree_eq_weight_one]
    apply Classical.byContradiction
    intro hn
    have he := congrArg (fun P : (MvPolynomial σ ℂ)[X] => MvPolynomial.coeff a (P.coeff a.degree)) h
    change MvPolynomial.coeff a ((scaleAllPolyVars σ ℂ p).coeff a.degree) =
      MvPolynomial.coeff a ((Polynomial.X^d * Polynomial.C p).coeff a.degree) at he
    rw [coefficient_of_scaled_monomial_degree,if_pos rfl,
      Polynomial.X_pow_mul_C,Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial] at he
    simp [show d ≠ a.degree from Ne.symm hn] at he
    exact ha he

#print axioms isHomogeneous_iff_scale_all_variables
end PPTRank
