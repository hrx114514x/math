import Suite.RankV10MaximalMinorSyzygy
import Mathlib.Analysis.Complex.Polynomial.Basic

open scoped Matrix Polynomial BigOperators
namespace PPTRank
set_option maxHeartbeats 2350000

private theorem univariate_eq_on_rank_open (p q d : ℂ[X]) (hd : d ≠ 0)
    (h : ∀ z : ℂ, d.eval z ≠ 0 → p.eval z = q.eval z) : p = q := by
  apply mul_left_cancel₀ hd
  apply Polynomial.funext
  intro z
  rw [Polynomial.eval_mul,Polynomial.eval_mul]
  by_cases he : d.eval z = 0
  · simp [he]
  · rw [h z he]

private theorem deleted_column_kernel_determines_vector
    {n : ℕ} (A : Matrix (Fin n) (Fin (n+1)) ℂ) (j₀ : Fin (n+1))
    (hd : (A.submatrix id j₀.succAbove).det ≠ 0)
    (w : Fin (n+1) → ℂ) (hw : A *ᵥ w = 0) (hw₀ : w j₀ = 0) :
    w = 0 := by
  let B := A.submatrix id j₀.succAbove
  have hB : B *ᵥ (w ∘ j₀.succAbove) = 0 := by
    funext i
    have hi := congrFun hw i
    change (∑ j, A i j * w j) = 0 at hi
    rw [Fin.sum_univ_succAbove _ j₀,hw₀,mul_zero,zero_add] at hi
    exact hi
  have hI : Function.Injective B.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  have htail : w ∘ j₀.succAbove = 0 := hI (by simpa using hB)
  funext j
  by_cases h : j=j₀
  · simpa [h] using hw₀
  · obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq h
    exact hk ▸ congrFun htail k

/-- A primitive polynomial kernel vector of a genuine full-row-rank
n by n+1 pencil generates all polynomial kernel vectors. The proof uses
pointwise actual rank on one maximal-minor open, then denominator
cancellation from the primitive coordinates. -/
theorem primitive_full_row_rank_polynomial_kernel_generates
    {n : ℕ} (A : Matrix (Fin n) (Fin (n+1)) ℂ[X])
    (j₀ : Fin (n+1)) (hd : (A.submatrix id j₀.succAbove).det ≠ 0)
    (f g : Fin (n+1) → ℂ[X]) (hf : A *ᵥ f = 0) (hg : A *ᵥ g = 0)
    (hf0 : f j₀ ≠ 0)
    (hprim : ∀ p : ℂ[X], Irreducible p → ∃ i, ¬ p ∣ f i) :
    ∃ p : ℂ[X], ∀ j, g j = f j * p := by
  classical
  let D := (A.submatrix id j₀.succAbove).det
  have hcross (j : Fin (n+1)) : f j₀ * g j = g j₀ * f j := by
    apply univariate_eq_on_rank_open _ _ D hd
    intro z hz
    let B := A.map (Polynomial.evalRingHom z)
    let u := Polynomial.evalRingHom z ∘ f
    let v := Polynomial.evalRingHom z ∘ g
    have hB : (B.submatrix id j₀.succAbove).det ≠ 0 := by
      change ((Polynomial.evalRingHom z).mapMatrix (A.submatrix id j₀.succAbove)).det ≠ 0
      rwa [← RingHom.map_det]
    have hu : B *ᵥ u = 0 := by
      funext i
      change (A.map (Polynomial.evalRingHom z) *ᵥ (Polynomial.evalRingHom z ∘ f)) i = 0
      rw [← RingHom.map_mulVec,hf]
      simp
    have hv : B *ᵥ v = 0 := by
      funext i
      change (A.map (Polynomial.evalRingHom z) *ᵥ (Polynomial.evalRingHom z ∘ g)) i = 0
      rw [← RingHom.map_mulVec,hg]
      simp
    let w := u j₀ • v - v j₀ • u
    have hw : B *ᵥ w = 0 := by
      change B.mulVecLin (u j₀ • v - v j₀ • u) = 0
      rw [map_sub,map_smul,map_smul]
      change u j₀ • (B *ᵥ v) - v j₀ • (B *ᵥ u) = 0
      rw [hu,hv,smul_zero,smul_zero,sub_self]
    have h0 := deleted_column_kernel_determines_vector B j₀ hB w hw
      (by change u j₀*v j₀ - v j₀*u j₀ = 0; ring)
    have hh := congrFun h0 j
    change u j₀*v j - v j₀*u j = 0 at hh
    rw [Polynomial.eval_mul,Polynomial.eval_mul]
    exact sub_eq_zero.mp hh
  exact compatible_cramer_cross_products_have_global_coordinate f g j₀ hf0 hcross hprim

/-- A vector of complex polynomial coordinates with no common finite
zero has no common irreducible factor. -/
theorem polynomial_vector_no_common_zero_primitive
    {J : Type*} (f : J → ℂ[X]) (h : ∀ z : ℂ, ∃ j, (f j).eval z ≠ 0) :
    ∀ p : ℂ[X], Irreducible p → ∃ j, ¬ p ∣ f j := by
  intro p hp
  obtain ⟨z,hz⟩ := Complex.exists_root (Polynomial.degree_pos_of_irreducible hp)
  obtain ⟨j,hj⟩ := h z
  refine ⟨j,fun h => ?_⟩
  obtain ⟨q,hq⟩ := h
  exact hj (by rw [hq,Polynomial.eval_mul,Polynomial.IsRoot.def.mp hz,zero_mul])

#print axioms primitive_full_row_rank_polynomial_kernel_generates
#print axioms polynomial_vector_no_common_zero_primitive
end PPTRank
