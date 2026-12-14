import Suite.RankV10PencilAffineJetBudget
import Suite.RankV10AffineJetExcision

namespace PPTRank
open MvPolynomial
open scoped Matrix BigOperators
set_option maxHeartbeats 2400000

/-- Complete affine conservation from the two literal pencil
conditions: no extra rank-drop points in the chart, and leading-layer
generation at each listed rank-drop point. Orders are actual nullities;
nothing about projective intersection multiplicity is assumed. -/
theorem actual_affine_pencil_conservation_of_clean_leading_layers
    {J : Type*} [Fintype J] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin n) (MvPolynomial (Option (Fin 2)) ℂ))
    (hA : ∀ i j, (A i j).IsHomogeneous 1)
    (hLine : ∀ x : Option (Fin 2) → ℂ, x none = 0 → x ≠ 0 →
      ∃ j : Fin (n+1), eval x (A.submatrix j.succAbove id).det ≠ 0)
    (x : J → Fin 2 → ℂ) (hx : Function.Injective x)
    (hzero : zeroLocus (signedMaximalMinorIdeal (A.map dehomAtOne)) ⊆ Set.range x)
    (hK : ∀ j, 0 < Module.finrank ℂ (LinearMap.ker
      (((A.map dehomAtOne).map (MvPolynomial.eval (x j))).mulVecLin)))
    (hLead : ∀ j, let k := Module.finrank ℂ (LinearMap.ker
      (((A.map dehomAtOne).map (MvPolynomial.eval (x j))).mulVecLin))
      (affineJetPointIdeal (x j))^k ≤ signedMaximalMinorIdeal (A.map dehomAtOne) ⊔
        (affineJetPointIdeal (x j))^(k+1)) :
    (∑ j, (Module.finrank ℂ (LinearMap.ker
      (((A.map dehomAtOne).map (MvPolynomial.eval (x j))).mulVecLin))+1).choose 2) =
      (n+1).choose 2 := by
  let B := A.map dehomAtOne
  let I := signedMaximalMinorIdeal B
  let k (j : J) := Module.finrank ℂ (LinearMap.ker ((B.map (MvPolynomial.eval (x j))).mulVecLin))
  have hlow (j : J) : I ≤ (affineJetPointIdeal (x j))^(k j) :=
    maximal_minor_ideal_le_affine_point_power_of_kernel B (x j)
  have hI := affine_ideal_eq_intersection_of_spanning_jet_layers I x k hzero hlow hLead
  have haff := affine_determinantal_total_length A hA hLine
  rw [map_signed_maximal_minor_ideal] at haff
  have hval : Module.finrank ℂ (MvPolynomial (Fin 2) ℂ ⧸ I) = _ := haff
  rw [hI,affine_jet_crt_finrank x hx k hK] at hval
  exact hval

#print axioms actual_affine_pencil_conservation_of_clean_leading_layers
end PPTRank
