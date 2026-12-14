import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic

namespace PPTRank
open scoped BigOperators Polynomial
set_option maxHeartbeats 2000000

/-- The affine rational normal vector built from its actual
coefficient basis. -/
noncomputable def normalCurve {V : Type*} [AddCommGroup V] [Module ℂ V] {k : ℕ}
    (w : Fin (k+1) → V) (x : ℂ) : V :=
  ∑ j : Fin (k+1), x^(j:ℕ) • w j

theorem actual_normal_curve_nonzero
    {V : Type*} [AddCommGroup V] [Module ℂ V] {k : ℕ}
    (w : Fin (k+1) → V) (hw : LinearIndependent ℂ w) (x : ℂ) :
    normalCurve w x ≠ 0 := by
  intro H
  have h := Fintype.linearIndependent_iff.mp hw (fun j => x^(j:ℕ)) (show ∑ j : Fin (k+1), x^(j:ℕ) • w j = 0 from H) 0
  simpa using h

/-- Projective injectivity of the actual finite-parameter normal
curve. Only the first two independent coefficients are needed. -/
theorem actual_normal_curve_proportional_forces_parameter_eq
    {V : Type*} [AddCommGroup V] [Module ℂ V] {k : ℕ} (hk : 0 < k)
    (w : Fin (k+1) → V) (hw : LinearIndependent ℂ w) (s t c : ℂ)
    (he : normalCurve w s = c • normalCurve w t) :
    s=t := by
  have hCoeff : ∀ i : Fin (k+1), s^(i:ℕ)-c*t^(i:ℕ)=0 := by
    apply Fintype.linearIndependent_iff.mp hw
    simp only [sub_smul,mul_smul,Finset.sum_sub_distrib,← Finset.smul_sum]
    change normalCurve w s - c • normalCurve w t = 0
    rw [he,sub_self]
  have hc : c=1 := by
    have h₀ := hCoeff 0
    simp only [Fin.val_zero,pow_zero,mul_one,sub_eq_zero] at h₀
    exact h₀.symm
  let j : Fin (k+1) := ⟨1,by omega⟩
  have h₁ := hCoeff j
  simpa [hc,j,sub_eq_zero] using h₁

/-- A hyperplane that does not contain the normal curve meets it in
at most k finite parameters, counted here as distinct coordinates. -/
theorem actual_normal_curve_hyperplane_finite_intersection_bound
    {V : Type*} [AddCommGroup V] [Module ℂ V] {k : ℕ}
    (w : Fin (k+1) → V) (ℓ : V →ₗ[ℂ] ℂ)
    (hne : ∃ i, ℓ (w i) ≠ 0) (S : Finset ℂ)
    (hS : ∀ x ∈ S, ℓ (normalCurve w x) = 0) : S.card ≤ k := by
  classical
  let P : ℂ[X] := ∑ j : Fin (k+1), Polynomial.monomial (j:ℕ) (ℓ (w j))
  have hP (i : Fin (k+1)) : P.coeff i = ℓ (w i) := by
    change (∑ j : Fin (k+1), Polynomial.monomial (j:ℕ) (ℓ (w j))).coeff (i:ℕ) = _
    rw [Polynomial.finset_sum_coeff,Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [Polynomial.coeff_monomial,show (b:ℕ) ≠ i from fun H => hb (Fin.ext H)]
    · simp
  obtain ⟨i,hi⟩ := hne
  have hP0 : P ≠ 0 := fun H => hi (by
    have hPi := hP i
    rw [H,Polynomial.coeff_zero] at hPi
    exact hPi.symm)
  have hd : P.natDegree ≤ k := by
    change (∑ j : Fin (k+1), Polynomial.monomial (j:ℕ) (ℓ (w j))).natDegree ≤ k
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ j.2)
  have hEval (x : ℂ) : P.eval x = ℓ (normalCurve w x) := by
    simp only [P,normalCurve,Polynomial.eval_finset_sum,Polynomial.eval_monomial,map_sum,map_smul,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  have hs : S ⊆ P.roots.toFinset := by
    intro x hx
    apply Multiset.mem_toFinset.mpr
    rw [Polynomial.mem_roots hP0,Polynomial.IsRoot,hEval]
    exact hS x hx
  exact (Finset.card_le_card hs).trans ((Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans hd))

#print axioms actual_normal_curve_nonzero
#print axioms actual_normal_curve_proportional_forces_parameter_eq
#print axioms actual_normal_curve_hyperplane_finite_intersection_bound
end PPTRank
