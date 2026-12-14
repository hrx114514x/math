import Suite.RankV10MaximalMinorSyzygy

open scoped Matrix Polynomial
namespace PPTRank
set_option maxHeartbeats 1900000

/-- Saturation of the actual polynomial matrix image across a codimension-two
rank-drop set. Unlike the homogeneous constant-shift result, the right-hand
side can have any degree and the output is a full polynomial vector. This
is the extension step needed by a determinantal (Hilbert–Burch) route. -/
theorem global_polynomial_matrix_solution_of_coprime_minors
    {σ n J : Type*} [Fintype σ] [Fintype n] [DecidableEq n] 
    (A : J → Matrix n n (MvPolynomial σ ℂ)) (b : J → n → MvPolynomial σ ℂ)
    (j₀ : J) (hne : (A j₀).det ≠ 0)
    (hcop : ∀ g : MvPolynomial σ ℂ, Irreducible g → ¬ ∀ j, g ∣ (A j).det)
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
      (fun p hp => not_forall.mp (hcop p hp))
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


theorem maximal_minor_syzygy_is_polynomial_matrix_image_of_coprime
    {σ : Type*} [Fintype σ] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin n) (MvPolynomial σ ℂ)) (b : Fin (n+1) → MvPolynomial σ ℂ)
    (j₀ : Fin (n+1)) (hne : (A.submatrix j₀.succAbove id).det ≠ 0)
    (hcop : ∀ g : MvPolynomial σ ℂ, Irreducible g → ¬ ∀ j : Fin (n+1), g ∣ (A.submatrix j.succAbove id).det)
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
  obtain ⟨c,hc⟩ := global_polynomial_matrix_solution_of_coprime_minors
    A' b' j₀ hne hcop (fun z hz => by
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

#print axioms maximal_minor_syzygy_is_polynomial_matrix_image_of_coprime
end PPTRank
