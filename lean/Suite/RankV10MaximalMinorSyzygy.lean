import Suite.RankV10PolynomialImageSaturation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped Matrix BigOperators
namespace PPTRank
set_option maxHeartbeats 2100000

/-- The b-column followed by the n columns of a rectangular matrix.
Vanishing of its determinant is the signed-maximal-minor syzygy. -/
def augmentColumn {R : Type*} {n : ℕ} (A : Matrix (Fin (n+1)) (Fin n) R)
    (b : Fin (n+1) → R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of fun i => Fin.cons (b i) (A i)

/-- Over complex numbers, the signed-maximal-minor syzygy gives a
genuine linear solution at any nonvanishing maximal minor. -/
theorem maximal_minor_syzygy_has_solution_on_rank_open
    {n : ℕ} (A : Matrix (Fin (n+1)) (Fin n) ℂ) (b : Fin (n+1) → ℂ)
    (j : Fin (n+1)) (hj : (A.submatrix j.succAbove id).det ≠ 0)
    (hsyzygy : (augmentColumn A b).det = 0) :
    ∃ x : Fin n → ℂ, A *ᵥ x = b := by
  let M := augmentColumn A b
  have hNi : ¬ Function.Injective M.mulVecLin := by
    intro hi
    have hM : IsUnit M := Matrix.mulVec_injective_iff_isUnit.mp hi
    have hd := (Matrix.isUnit_iff_isUnit_det M).mp hM
    exact hd.ne_zero hsyzygy
  have hn : LinearMap.ker M.mulVecLin ≠ ⊥ := fun h => hNi (LinearMap.ker_eq_bot.mp h)
  obtain ⟨w,hw,hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  let v : Fin n → ℂ := fun i => w i.succ
  have he (i : Fin (n+1)) : b i * w 0 + (A *ᵥ v) i = 0 := by
    have hh := congrFun (LinearMap.mem_ker.mp hw) i
    simpa only [M,augmentColumn,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
      Fin.sum_univ_succ,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,v,Pi.zero_apply] using hh
  have hr : w 0 ≠ 0 := by
    intro hz
    have hv : (A.submatrix j.succAbove id) *ᵥ v = 0 := by
      funext i
      have h := he (j.succAbove i)
      rw [hz,mul_zero,zero_add] at h
      exact h
    have hi : Function.Injective (A.submatrix j.succAbove id).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hj))
    have hv0 : v = 0 := hi (by simpa using hv)
    apply hw0
    funext i
    refine Fin.cases hz (fun k => ?_) i
    exact congrFun hv0 k
  refine ⟨-(w 0)⁻¹ • v,?_⟩
  funext i
  have h' : (A *ᵥ v) i = -(b i * w 0) := eq_neg_of_add_eq_zero_right (he i)
  change (A.mulVecLin (-(w 0)⁻¹ • v)) i = b i
  rw [map_smul]
  change -(w 0)⁻¹ * (A *ᵥ v) i = b i
  rw [h']
  field_simp

/-- Actual syzygy saturation for all signed maximal minors of an
(n+1)×n polynomial matrix. This is the exactness-middle part of the
determinantal route to the intersection count; it does not yet
derive the Hilbert polynomial or local multiplicity. -/
theorem maximal_minor_syzygy_is_polynomial_matrix_image
    {σ I : Type*} [Fintype σ] [Fintype I] {n : ℕ}
    (W : I → Submodule ℂ (σ → ℂ))
    (codim : ∀ i, Module.finrank ℂ (W i) + 2 ≤ Module.finrank ℂ (σ → ℂ))
    (A : Matrix (Fin (n+1)) (Fin n) (MvPolynomial σ ℂ)) (b : Fin (n+1) → MvPolynomial σ ℂ)
    (j₀ : Fin (n+1)) (hne : (A.submatrix j₀.succAbove id).det ≠ 0)
    (rankDrop : ∀ x, (∀ j : Fin (n+1), MvPolynomial.eval x (A.submatrix j.succAbove id).det = 0) →
      ∃ i, x ∈ W i)
    (hsyzygy : (augmentColumn A b).det = 0) :
    ∃ c : Fin n → MvPolynomial σ ℂ, A *ᵥ c = b := by
  classical
  let A' (j : Fin (n+1)) := A.submatrix j.succAbove id
  let b' (j : Fin (n+1)) := b ∘ j.succAbove
  have hA' (z : σ → ℂ) (j : Fin (n+1)) :
      (MvPolynomial.eval z).mapMatrix (A' j) =
      (A.map (MvPolynomial.eval z)).submatrix j.succAbove id := rfl
  have hdet (z : σ → ℂ) :
      (augmentColumn (A.map (MvPolynomial.eval z)) (MvPolynomial.eval z ∘ b)).det = 0 := by
    have hmap : augmentColumn (A.map (MvPolynomial.eval z)) (MvPolynomial.eval z ∘ b) =
        (MvPolynomial.eval z).mapMatrix (augmentColumn A b) := by
      apply Matrix.ext
      intro i j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [augmentColumn]
      · simp [augmentColumn]
    rw [hmap,← RingHom.map_det,hsyzygy,map_zero]
  have hSol (z : σ → ℂ) (hz : MvPolynomial.eval z (A' j₀).det ≠ 0) :
      ∃ x : Fin n → ℂ, (A.map (MvPolynomial.eval z)) *ᵥ x = MvPolynomial.eval z ∘ b := by
    apply maximal_minor_syzygy_has_solution_on_rank_open _ _ j₀ _ (hdet z)
    rwa [← hA',← RingHom.map_det]
  have hmin (z : σ → ℂ) (x : Fin n → ℂ)
      (h : (A.map (MvPolynomial.eval z)) *ᵥ x = MvPolynomial.eval z ∘ b)
      (j : Fin (n+1)) :
      (MvPolynomial.eval z).mapMatrix (A' j) *ᵥ x = MvPolynomial.eval z ∘ b' j := by
    funext i
    exact congrFun h (j.succAbove i)
  obtain ⟨c,hc⟩ := global_polynomial_matrix_solution_of_pointwise_codim_two
    W codim A' b' j₀ hne rankDrop (fun z hz => by
      obtain ⟨x,hx⟩ := hSol z hz
      exact ⟨x,hmin z x hx⟩)
  refine ⟨c,?_⟩
  funext i
  apply polynomial_eq_of_agree_on_basic_open _ _ (A' j₀).det hne
  intro z hz
  obtain ⟨x,hx⟩ := hSol z hz
  have hi : Function.Injective ((MvPolynomial.eval z).mapMatrix (A' j₀)).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
        (by rwa [← RingHom.map_det])))
  have he : MvPolynomial.eval z ∘ c = x := by
    apply hi
    rw [hmin z x hx j₀]
    funext k
    change ((A' j₀).map (MvPolynomial.eval z) *ᵥ (MvPolynomial.eval z ∘ c)) k =
      MvPolynomial.eval z (b' j₀ k)
    rw [← RingHom.map_mulVec, hc j₀]
  have hmap : MvPolynomial.eval z ((A *ᵥ c) i) =
      (A.map (MvPolynomial.eval z) *ᵥ (MvPolynomial.eval z ∘ c)) i := by
    simp [Matrix.mulVec,dotProduct,Function.comp_def]
  rw [hmap,he]
  exact congrFun hx i

#print axioms maximal_minor_syzygy_has_solution_on_rank_open
#print axioms maximal_minor_syzygy_is_polynomial_matrix_image
end PPTRank
