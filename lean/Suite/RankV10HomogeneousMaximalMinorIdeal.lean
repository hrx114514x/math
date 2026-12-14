import Suite.RankV10GradedCofactorMaps
import Suite.RankV10MaximalMinorIdealChanges
import Suite.RankV10HomogeneousScaleEquivalence
import Suite.RankV10GradedIdealTransition

namespace PPTRank
open scoped Matrix BigOperators Polynomial
open MvPolynomial
set_option maxHeartbeats 2400000

private theorem scale_coeff_eq_component {σ : Type*} (p : MvPolynomial σ ℂ) (m : ℕ) :
    (scaleAllPolyVars σ ℂ p).coeff m = homogeneousComponent m p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
    have h₀ : (monomial d a : MvPolynomial σ ℂ).IsHomogeneous d.degree := by
      rw [Finsupp.degree_eq_weight_one]
      exact isWeightedHomogeneous_monomial (1 : σ → ℕ) d a rfl
    rw [(isHomogeneous_iff_scale_all_variables _ _).mp h₀,homogeneousComponent_of_mem h₀,
      Polynomial.X_pow_mul_C,Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial]
    by_cases h : m = d.degree <;> simp [h,eq_comm]
  | add p q hp hq => simp only [map_add,Polynomial.coeff_add,hp,hq]

private theorem homogeneousComponent_mul_homogeneous_right {σ : Type*} (a b : MvPolynomial σ ℂ)
    {n : ℕ} (hb : b.IsHomogeneous n) (m : ℕ) :
    homogeneousComponent m (a*b) =
      if n ≤ m then homogeneousComponent (m-n) a * b else 0 := by
  classical
  simp only [← scale_coeff_eq_component, map_mul,(isHomogeneous_iff_scale_all_variables _ _).mp hb]
  rw [mul_left_comm, Polynomial.coeff_X_pow_mul', Polynomial.coeff_mul_C]

private theorem signed_cofactor_homogeneous {σ : Type*} {n : ℕ} 
    (A : Matrix (Fin (n+1)) (Fin n) (MvPolynomial σ ℂ))
    (hA : ∀ i j, (A i j).IsHomogeneous 1) (i : Fin (n+1)) :
    (((-1 : MvPolynomial σ ℂ)^(i:ℕ)) * (A.submatrix i.succAbove id).det).IsHomogeneous n := by
  have hs : ((-1 : MvPolynomial σ ℂ)^(i:ℕ)).IsHomogeneous 0 := by
    simpa only [map_pow,map_neg,map_one] using
      (MvPolynomial.isHomogeneous_C (σ := σ) ((-1:ℂ)^(i:ℕ)))
  simpa only [zero_add] using hs.mul
    (determinant_of_homogeneous_linear_forms (A.submatrix i.succAbove id) (fun j k => hA _ _))

/-- The literal maximal-minor ideal is homogeneous, and its degree
d+n+1 part is exactly the graded cofactor-map range. -/
theorem homogeneous_maximal_minor_ideal_and_range {σ : Type*} {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin n) (MvPolynomial σ ℂ))
    (hA : ∀ i j, (A i j).IsHomogeneous 1) :
    (∀ p ∈ signedMaximalMinorIdeal A, ∀ m, homogeneousComponent m p ∈ signedMaximalMinorIdeal A) ∧
    (∀ d, idealOnHomogeneousGrade (signedMaximalMinorIdeal A) (d+n+1) =
      LinearMap.range (gradedMaximalMinorMap A hA d)) := by
  classical
  let q (i : Fin (n+1)) := (-1 : MvPolynomial σ ℂ)^(i:ℕ) * (A.submatrix i.succAbove id).det
  have hq (i : Fin (n+1)) : (q i).IsHomogeneous n := signed_cofactor_homogeneous A hA i
  have hrepr (p : MvPolynomial σ ℂ) (hp : p ∈ signedMaximalMinorIdeal A) :
      ∃ b : Fin (n+1) → MvPolynomial σ ℂ, (∑ i, b i*q i) = p := by
    rw [signed_maximal_minor_ideal_eq_range] at hp
    obtain ⟨b,hb⟩ := hp
    exact ⟨b,hb⟩
  have mem (b : Fin (n+1) → MvPolynomial σ ℂ) : (∑ i, b i*q i) ∈ signedMaximalMinorIdeal A := by
    rw [signed_maximal_minor_ideal_eq_range]
    exact ⟨b,rfl⟩
  refine ⟨?_,?_⟩
  · intro p hp m
    obtain ⟨b,rfl⟩ := hrepr p hp
    rw [map_sum]
    simp_rw [homogeneousComponent_mul_homogeneous_right _ _ (hq _)]
    by_cases hm : n ≤ m
    · simp only [if_pos hm]
      exact mem (fun i => homogeneousComponent (m-n) (b i))
    · simp only [if_neg hm,Finset.sum_const_zero,Ideal.zero_mem]
  · intro d
    apply le_antisymm
    · intro p hp
      obtain ⟨b,hb⟩ := hrepr p hp
      let c : HomogeneousColumn σ (d+1) (Fin (n+1)) := fun i =>
        ⟨homogeneousComponent (d+1) (b i),homogeneousComponent_isHomogeneous _ _⟩
      refine ⟨c,Subtype.ext ?_⟩
      have he := congrArg (homogeneousComponent (d+n+1)) hb
      rw [map_sum,homogeneousComponent_of_mem p.2,if_pos rfl] at he
      simp_rw [homogeneousComponent_mul_homogeneous_right _ _ (hq _),
        if_pos (show n ≤ d+n+1 by omega),show d+n+1-n = d+1 by omega] at he
      exact he
    · rintro _ ⟨c,rfl⟩
      exact mem (fun i => c i)

#print axioms homogeneous_maximal_minor_ideal_and_range
end PPTRank
