import Suite.RankV10HomogeneousAffineIdealLift
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace PPTRank
open MvPolynomial
set_option maxHeartbeats 2000000

noncomputable abbrev idealOnHomogeneousGrade {σ : Type*}
    (I : Ideal (MvPolynomial σ ℂ)) (D : ℕ) :
    Submodule ℂ (homogeneousSubmodule σ ℂ D) :=
  (I.restrictScalars ℂ).comap (homogeneousSubmodule σ ℂ D).subtype

noncomputable def homogeneousCoordinateTransition {σ : Type*} (i : σ)
    (d : ℕ) : homogeneousSubmodule σ ℂ d →ₗ[ℂ] homogeneousSubmodule σ ℂ (d+1) where
  toFun q := ⟨X i * (q : MvPolynomial σ ℂ),(by simpa [Nat.add_comm] using (isHomogeneous_X (R := ℂ) i).mul q.2)⟩
  map_add' x y := by apply Subtype.ext; exact mul_add (X i) (x : MvPolynomial σ ℂ) y
  map_smul' c x := by apply Subtype.ext; exact mul_smul_comm c (X i) (x : MvPolynomial σ ℂ)

noncomputable def homogeneousIdealTransition {σ : Type*} (i : σ)
    (I : Ideal (MvPolynomial σ ℂ)) (d : ℕ) :
    ((homogeneousSubmodule σ ℂ d) ⧸ idealOnHomogeneousGrade I d) →ₗ[ℂ]
    ((homogeneousSubmodule σ ℂ (d+1)) ⧸ idealOnHomogeneousGrade I (d+1)) :=
  (idealOnHomogeneousGrade I d).liftQ
    ((idealOnHomogeneousGrade I (d+1)).mkQ.comp (homogeneousCoordinateTransition i d)) (by
      intro x hx
      rw [LinearMap.mem_ker]
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact I.mul_mem_left _ hx)

theorem homogeneous_ideal_transition_surjective_of_grade_step {σ : Type*} (i : σ)
    (I : Ideal (MvPolynomial σ ℂ)) (d : ℕ)
    (h : ∀ p : MvPolynomial σ ℂ, p.IsHomogeneous (d+1) →
      ∃ q r, q ∈ I ∧ q.IsHomogeneous (d+1) ∧ r.IsHomogeneous d ∧ p = q + X i * r) :
    Function.Surjective (homogeneousIdealTransition i I d) := by
  intro y
  obtain ⟨p,rfl⟩ := Submodule.Quotient.mk_surjective (idealOnHomogeneousGrade I (d+1)) y
  obtain ⟨q,r,hIq,hq,hr,he⟩ := h p p.2
  refine ⟨Submodule.Quotient.mk (⟨r,hr⟩ : homogeneousSubmodule σ ℂ d),?_⟩
  change Submodule.Quotient.mk (⟨X i * r, _⟩ : homogeneousSubmodule σ ℂ (d+1)) = _
  rw [Submodule.Quotient.eq (p := idealOnHomogeneousGrade I (d+1))]
  change X i * r - (p : MvPolynomial σ ℂ) ∈ I
  rw [he,show X i * r - (q + X i * r) = -q by ring]
  exact I.neg_mem hIq

/-- Equal eventual Hilbert dimensions and no rank drop at infinity
force the homogeneous transitions to be genuine isomorphisms. -/
theorem stable_homogeneous_ideal_transition_injective
    {σ : Type*} [Fintype σ] [∀ d : ℕ, FiniteDimensional ℂ (homogeneousSubmodule σ ℂ d)]
    (i : σ) (I : Ideal (MvPolynomial σ ℂ))
    (hI : ∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I)
    (hInf : zeroLocus (I ⊔ Ideal.span {X i}) ⊆ ({0}:Set (σ → ℂ)))
    (D₀ c : ℕ)
    (hFin : ∀ d ≥ D₀, Module.finrank ℂ ((homogeneousSubmodule σ ℂ d) ⧸
      idealOnHomogeneousGrade I d) = c) :
    ∃ D : ℕ, D₀ ≤ D ∧ ∀ d ≥ D, Function.Injective (homogeneousIdealTransition i I d) := by
  obtain ⟨E,hE⟩ := origin_only_at_infinity_gives_high_grade_surjective_step i I hI hInf
  refine ⟨max D₀ E,le_max_left ..,fun d hd => ?_⟩
  have hD : D₀ ≤ d := (le_max_left D₀ E).trans hd
  have h' : E ≤ d := (le_max_right D₀ E).trans hd
  have hSurj := homogeneous_ideal_transition_surjective_of_grade_step i I d (hE d h')
  have heq : Module.finrank ℂ ((homogeneousSubmodule σ ℂ d) ⧸ idealOnHomogeneousGrade I d) =
      Module.finrank ℂ ((homogeneousSubmodule σ ℂ (d+1)) ⧸ idealOnHomogeneousGrade I (d+1)) := by
    rw [hFin d hD,hFin (d+1) (by omega)]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mpr hSurj

#print axioms stable_homogeneous_ideal_transition_injective
end PPTRank
