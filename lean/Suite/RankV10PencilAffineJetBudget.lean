import Suite.RankV10AffineDeterminantalLength
import Suite.RankV10AffineJetBudget
import Suite.RankV10PointKernelMinorOrder

namespace PPTRank
open MvPolynomial
open scoped Matrix BigOperators
set_option maxHeartbeats 2400000

/-- The actual affine maximal-minor ideal comes from the same
homogeneous pencil, not from a separately chosen ideal. -/
theorem map_signed_maximal_minor_ideal
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin n) R) :
    (signedMaximalMinorIdeal A).map f = signedMaximalMinorIdeal (A.map f) := by
  unfold signedMaximalMinorIdeal
  rw [Ideal.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨a,⟨i,hi⟩,rfl⟩
    refine ⟨i,?_⟩
    rw [← hi,map_mul,map_pow,map_neg,map_one,RingHom.map_det]
    rfl
  · rintro ⟨i,rfl⟩
    refine ⟨(-1:R)^(i:ℕ) * (A.submatrix i.succAbove id).det,⟨i,rfl⟩,?_⟩
    rw [map_mul,map_pow,map_neg,map_one,RingHom.map_det]
    rfl

/-- Finite rank-drop points of a genuine pencil with no rank drop at
infinity satisfy the sum-of-multiplicity LOWER-bound inequality.
Their actual kernel dimensions, not chosen formal weights, are
used. The exact old-configuration equality needs clean leading forms. -/
theorem actual_affine_pencil_nullity_jet_budget
    {J : Type*} [Fintype J] {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin (n+1)) (Fin n) (MvPolynomial (Option (Fin 2)) ℂ))
    (hA : ∀ i j, (A i j).IsHomogeneous 1)
    (hLine : ∀ x : Option (Fin 2) → ℂ, x none = 0 → x ≠ 0 →
      ∃ j : Fin (n+1), eval x (A.submatrix j.succAbove id).det ≠ 0)
    (x : J → Fin 2 → ℂ) (hx : Function.Injective x)
    (hK : ∀ j, 0 < Module.finrank ℂ (LinearMap.ker
      (((A.map dehomAtOne).map (MvPolynomial.eval (x j))).mulVecLin))) :
    (∑ j, (Module.finrank ℂ (LinearMap.ker
      (((A.map dehomAtOne).map (MvPolynomial.eval (x j))).mulVecLin))+1).choose 2) ≤
      (n+1).choose 2 := by
  let B := A.map dehomAtOne
  let I := signedMaximalMinorIdeal B
  let k (j : J) := Module.finrank ℂ (LinearMap.ker ((B.map (MvPolynomial.eval (x j))).mulVecLin))
  have ht : Module.finrank ℂ (MvPolynomial (Fin 2) ℂ ⧸ I) = (n+1).choose 2 := by
    rw [show I = (signedMaximalMinorIdeal A).map dehomAtOne from
      (map_signed_maximal_minor_ideal dehomAtOne A).symm]
    exact affine_determinantal_total_length A hA hLine
  letI : FiniteDimensional ℂ (MvPolynomial (Fin 2) ℂ ⧸ I) :=
    Module.finite_of_finrank_pos (by rw [ht]; exact Nat.choose_pos (by omega))
  rw [← ht]
  exact affine_jet_budget x hx k hK I (fun j =>
    maximal_minor_ideal_le_affine_point_power_of_kernel B (x j))

#print axioms map_signed_maximal_minor_ideal
#print axioms actual_affine_pencil_nullity_jet_budget
end PPTRank
