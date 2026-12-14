import Suite.RankV10PointwiseSharedShift

open scoped Matrix Polynomial
namespace PPTRank
set_option maxHeartbeats 1900000

/-- Saturation of the actual polynomial matrix image across a codimension-two
rank-drop set. Unlike the homogeneous constant-shift result, the right-hand
side can have any degree and the output is a full polynomial vector. This
is the extension step needed by a determinantal (Hilbert–Burch) route. -/
theorem global_polynomial_matrix_solution_of_pointwise_codim_two
    {σ n I J : Type*} [Fintype σ] [Fintype n] [DecidableEq n] [Fintype I]
    (W : I → Submodule ℂ (σ → ℂ))
    (codim : ∀ i, Module.finrank ℂ (W i) + 2 ≤ Module.finrank ℂ (σ → ℂ))
    (A : J → Matrix n n (MvPolynomial σ ℂ)) (b : J → n → MvPolynomial σ ℂ)
    (j₀ : J) (hne : (A j₀).det ≠ 0)
    (rankDrop : ∀ x, (∀ j, MvPolynomial.eval x (A j).det = 0) → ∃ i, x ∈ W i)
    (sol : ∀ z, MvPolynomial.eval z (A j₀).det ≠ 0 →
      ∃ x : n → ℂ, ∀ j, (MvPolynomial.eval z).mapMatrix (A j) *ᵥ x = MvPolynomial.eval z ∘ b j) :
    ∃ c : n → MvPolynomial σ ℂ, ∀ j, A j *ᵥ c = b j := by
  classical
  have hnum (z : σ → ℂ) (x : n → ℂ) (j : J)
      (hs : (MvPolynomial.eval z).mapMatrix (A j) *ᵥ x = MvPolynomial.eval z ∘ b j)
      (k : n) :
      MvPolynomial.eval z ((A j).cramer (b j) k) = MvPolynomial.eval z (A j).det * x k := by
    rw [map_cramer_numerator, Matrix.cramer_eq_adjugate_mulVec,
      cramer_num_eq_minor_times_coordinate _ x _ hs, RingHom.map_det]
  have hagree (j : J) (k : n) :
      (A j₀).det * (A j).cramer (b j) k = (A j₀).cramer (b j₀) k * (A j).det := by
    apply polynomial_eq_of_agree_on_basic_open _ _ (A j₀).det hne
    intro z hz
    obtain ⟨x,hx⟩ := sol z hz
    rw [map_mul,map_mul,hnum z x j (hx j) k,hnum z x j₀ (hx j₀) k]
    ring
  have hc (k : n) : ∃ c : MvPolynomial σ ℂ,
      ∀ j, (A j).cramer (b j) k = (A j).det * c :=
    compatible_cramer_cross_products_have_global_coordinate
      (fun j => (A j).det) (fun j => (A j).cramer (b j) k) j₀ hne (fun j => hagree j k)
      (no_common_irreducible_factor_of_codim_two_union W codim (fun j => (A j).det) rankDrop)
  choose c hc using hc
  refine ⟨c,fun j => ?_⟩
  funext k
  apply polynomial_eq_of_agree_on_basic_open _ _ (A j₀).det hne
  intro z hz
  obtain ⟨x,hx⟩ := sol z hz
  have he (k : n) : MvPolynomial.eval z (c k) = x k := by
    have h := hnum z x j₀ (hx j₀) k
    rw [hc k j₀,map_mul] at h
    exact mul_left_cancel₀ hz h
  rw [RingHom.map_mulVec]
  have hv : MvPolynomial.eval z ∘ c = x := by
    funext i
    simpa using he i
  rw [hv]
  change ((MvPolynomial.eval z).mapMatrix (A j) *ᵥ x) k = (MvPolynomial.eval z ∘ b j) k
  exact congrFun (hx j) k

#print axioms global_polynomial_matrix_solution_of_pointwise_codim_two
end PPTRank
