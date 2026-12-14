import Suite.RankV10MaximalMinorSyzygy
import Suite.RankV10HomogeneousShift

open scoped Matrix Polynomial BigOperators
namespace PPTRank
set_option maxHeartbeats 2300000

/-- A linear polynomial matrix with a nonzero maximal minor has an exact
graded syzygy preimage: a degree d+1 right hand side with a polynomial
preimage has all preimage coordinates homogeneous of degree d.
The degree conditions are literal scale-all-variables identities. -/
theorem homogeneous_preimage_of_degree_one_polynomial_matrix
    {σ : Type*} {n : ℕ} (d : ℕ)
    (A : Matrix (Fin (n+1)) (Fin n) (MvPolynomial σ ℂ))
    (b : Fin (n+1) → MvPolynomial σ ℂ) (c : Fin n → MvPolynomial σ ℂ)
    (j : Fin (n+1)) (hj : (A.submatrix j.succAbove id).det ≠ 0)
    (hA : ∀ i k, scaleAllPolyVars σ ℂ (A i k) = Polynomial.X * Polynomial.C (A i k))
    (hb : ∀ i, scaleAllPolyVars σ ℂ (b i) = Polynomial.X^(d+1) * Polynomial.C (b i))
    (he : A *ᵥ c = b) :
    ∀ k, scaleAllPolyVars σ ℂ (c k) = Polynomial.X^d * Polynomial.C (c k) := by
  classical
  let T : Matrix (Fin (n+1)) (Fin n) (MvPolynomial σ ℂ)[X] := A.map Polynomial.C
  let v : Fin n → (MvPolynomial σ ℂ)[X] := scaleAllPolyVars σ ℂ ∘ c
  let w : Fin n → (MvPolynomial σ ℂ)[X] := fun k => Polynomial.X^d * Polynomial.C (c k)
  have hv (i : Fin (n+1)) :
      Polynomial.X * (T *ᵥ v) i = Polynomial.X^(d+1) * Polynomial.C (b i) := by
    have hh := congrArg (scaleAllPolyVars σ ℂ) (congrFun he i)
    rw [hb i] at hh
    rw [RingHom.map_mulVec] at hh
    have hl : (A.map (scaleAllPolyVars σ ℂ)) *ᵥ v = (Polynomial.X : (MvPolynomial σ ℂ)[X]) • (T *ᵥ v) := by
      funext i'
      simp only [T,Matrix.mulVec,dotProduct,Matrix.map_apply,Pi.smul_apply,smul_eq_mul,hA,
        Finset.mul_sum,mul_assoc]
    change ((A.map (scaleAllPolyVars σ ℂ)) *ᵥ v) i = _ at hh
    rwa [hl] at hh
  have hw (i : Fin (n+1)) :
      Polynomial.X * (T *ᵥ w) i = Polynomial.X^(d+1) * Polynomial.C (b i) := by
    have hh := congrArg Polynomial.C (congrFun he i)
    rw [RingHom.map_mulVec] at hh
    have hl : (T *ᵥ w) i = Polynomial.X^d * Polynomial.C (b i) := by
      rw [← hh]
      simp only [T,w,Matrix.mulVec,dotProduct,Matrix.map_apply,Function.comp_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hl, pow_succ']
    ring
  have huv : T *ᵥ v = T *ᵥ w := by
    funext i
    exact mul_left_cancel₀ Polynomial.X_ne_zero ((hv i).trans (hw i).symm)
  let D : Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ)[X] := T.submatrix j.succAbove id
  have hD : D.det ≠ 0 := by
    change ((Polynomial.C : MvPolynomial σ ℂ →+* (MvPolynomial σ ℂ)[X]).mapMatrix (A.submatrix j.succAbove id)).det ≠ 0
    rw [← RingHom.map_det]
    exact Polynomial.C_ne_zero.mpr hj
  have heD : D *ᵥ v = D *ᵥ w := by
    funext i
    exact congrFun huv (j.succAbove i)
  intro k
  have h₁ := cramer_num_eq_minor_times_coordinate D v (D *ᵥ w) heD k
  have h₂ := cramer_num_eq_minor_times_coordinate D w (D *ᵥ w) rfl k
  exact mul_left_cancel₀ hD (h₁.symm.trans h₂)

/-- Exactness of signed maximal minors on homogeneous polynomial inputs,
with the expected grading shift. This is the graded middle exactness in
the determinantal approach; global Hilbert-series and local intersection
lengths remain separate. -/
theorem homogeneous_maximal_minor_syzygy_has_graded_preimage
    {σ I : Type*} [Fintype σ] [Fintype I] {n : ℕ} (d : ℕ)
    (W : I → Submodule ℂ (σ → ℂ))
    (codim : ∀ i, Module.finrank ℂ (W i) + 2 ≤ Module.finrank ℂ (σ → ℂ))
    (A : Matrix (Fin (n+1)) (Fin n) (MvPolynomial σ ℂ)) (b : Fin (n+1) → MvPolynomial σ ℂ)
    (j : Fin (n+1)) (hj : (A.submatrix j.succAbove id).det ≠ 0)
    (rankDrop : ∀ x, (∀ j : Fin (n+1), MvPolynomial.eval x (A.submatrix j.succAbove id).det = 0) →
      ∃ i, x ∈ W i)
    (hA : ∀ i k, scaleAllPolyVars σ ℂ (A i k) = Polynomial.X * Polynomial.C (A i k))
    (hb : ∀ i, scaleAllPolyVars σ ℂ (b i) = Polynomial.X^(d+1) * Polynomial.C (b i))
    (hsyzygy : (augmentColumn A b).det = 0) :
    ∃ c : Fin n → MvPolynomial σ ℂ, A *ᵥ c = b ∧
      ∀ k, scaleAllPolyVars σ ℂ (c k) = Polynomial.X^d * Polynomial.C (c k) := by
  obtain ⟨c,hc⟩ := maximal_minor_syzygy_is_polynomial_matrix_image W codim A b j hj rankDrop hsyzygy
  exact ⟨c,hc,homogeneous_preimage_of_degree_one_polynomial_matrix d A b c j hj hA hb hc⟩

#print axioms homogeneous_preimage_of_degree_one_polynomial_matrix
#print axioms homogeneous_maximal_minor_syzygy_has_graded_preimage
end PPTRank
