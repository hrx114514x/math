import Suite.RankV10PencilKernelTruncation
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

open scoped Matrix Polynomial BigOperators
namespace PPTRank
set_option maxHeartbeats 2750000

open Polynomial

/-- A primitive-degree kernel vector of a degree-one pencil has linearly
independent coefficient vectors. A putative coefficient relation is
reversed to a scalar polynomial; removing its initial power of X
gives a missing coefficient, whose truncation would yield a smaller
nonzero kernel vector. -/
theorem minimal_pencil_kernel_coefficients_independent
    {I J : Type*} [Fintype J] (k : ℕ)
    (A : Matrix I J ℂ[X]) (hA : ∀ i j, (A i j).degree ≤ 1)
    (f : J → ℂ[X]) (hf : A *ᵥ f = 0)
    (j₀ : J) (hf₀ : (f j₀).coeff 0 ≠ 0)
    (minimal : ∀ g : J → ℂ[X], g ≠ 0 → A *ᵥ g = 0 → ∃ j, (k:WithBot ℕ) ≤ (g j).degree) :
    LinearIndependent ℂ (fun (i : Fin (k+1)) (j : J) => (f j).coeff i) := by
  classical
  rw [linearIndependent_iff_injective_fintypeLinearCombination,← LinearMap.ker_eq_bot,
    LinearMap.ker_eq_bot']
  intro a ha
  apply Classical.byContradiction
  intro hne
  let P : ℂ[X] := ∑ i : Fin (k+1), Polynomial.monomial (k-i.1) (a i)
  have hPcoeff (i : Fin (k+1)) : P.coeff (k-i.1) = a i := by
    simp only [P,Polynomial.finset_sum_coeff,Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      apply if_neg
      intro he
      apply hji
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      omega
    · simp
  have hP : P ≠ 0 := by
    intro h
    apply hne
    funext i
    have he := hPcoeff i
    rw [h,Polynomial.coeff_zero] at he
    exact he.symm
  have hPk : P.natDegree ≤ k := by
    apply Polynomial.natDegree_le_of_degree_le
    apply (Polynomial.degree_sum_le _ _).trans
    apply Finset.sup_le
    intro i _
    exact (Polynomial.degree_le_natDegree).trans (WithBot.coe_le_coe.mpr
      ((Polynomial.natDegree_monomial_le (a i)).trans (Nat.sub_le _ _)))
  have hmiss (j : J) : (P*f j).coeff k = 0 := by
    simp only [P,Finset.sum_mul,Polynomial.finset_sum_coeff]
    have hh := congrFun ha j
    simp only [Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hh
    rw [← hh]
    apply Finset.sum_congr rfl
    intro i _
    have hi : i.1 ≤ k := by omega
    have he := Polynomial.coeff_monomial_mul (f j) (k-i.1) i.1 (a i)
    rwa [show i.1+(k-i.1)=k by omega] at he
  let r := P.natTrailingDegree
  have hr : r ≤ k := (P.natTrailingDegree_le_natDegree).trans hPk
  obtain ⟨q,hq⟩ : (Polynomial.X:ℂ[X])^r ∣ P := Polynomial.X_pow_dvd_iff.mpr
    (fun a ha => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree ha)
  have hq0 : q.coeff 0 ≠ 0 := by
    have he : P.coeff r = q.coeff 0 := by
      rw [hq]
      simpa only [zero_add] using Polynomial.coeff_X_pow_mul q r 0
    rw [← he]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hP
  have hqmiss (j : J) : (q*f j).coeff (k-r) = 0 := by
    have h := hmiss j
    rw [hq,mul_assoc,← Nat.sub_add_cancel hr,Polynomial.coeff_X_pow_mul] at h
    exact h
  by_cases hr0 : k-r = 0
  · have h := hqmiss j₀
    rw [hr0,Polynomial.mul_coeff_zero] at h
    exact (mul_ne_zero hq0 hf₀) h
  obtain ⟨g,hg,hgA,hdeg⟩ := linear_pencil_kernel_truncation_at_missing_degree
    (Nat.pos_of_ne_zero hr0) A hA f hf q hq0 j₀ hf₀ hqmiss
  obtain ⟨j,hj⟩ := minimal g hg hgA
  exact (not_lt_of_ge hj) ((hdeg j).trans_le (WithBot.coe_le_coe.mpr (Nat.sub_le _ _)))

#print axioms minimal_pencil_kernel_coefficients_independent
end PPTRank
