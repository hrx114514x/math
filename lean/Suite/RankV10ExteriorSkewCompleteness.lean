import Suite.RankV10ExteriorSkewReconstruction
import Suite.RankV10SkewEntryEvaluation

namespace PPTRank
open scoped BigOperators
set_option maxHeartbeats 100000

/-- The associated basis projector on skew coordinates is explicit
at every coordinate: the antisymmetrizer (in the 2-normalization).
No abstract partial trace model or tensor-product topology is needed. -/
theorem skew_coordinate_completeness_entries
    {I P : Type*} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]
    (w : P → skewCoordinateSubspace I) (hw : LinearIndependent ℂ w)
    (hspan : Submodule.span ℂ (Set.range w) = ⊤)
    (hpair : ∀ p q, coordinateHermitianPairing (w p : I × I → ℂ) (w q : I × I → ℂ) =
      if p=q then 2 else 0) (i j k l : I) :
    (∑ p, (w p : I × I → ℂ) (i,j)*star ((w p : I × I → ℂ) (k,l))) =
      (if i=k then (1:ℂ) else 0)*(if j=l then 1 else 0) -
      (if i=l then 1 else 0)*(if j=k then 1 else 0) := by
  classical
  let u : I → ℂ := fun a => if a=k then 1 else 0
  let v : I → ℂ := fun a => if a=l then 1 else 0
  let z : skewCoordinateSubspace I := ⟨coordinateWedge u v,coordinate_wedge_mem_skew _ _⟩
  have he (p : P) :
      coordinateHermitianPairing (w p : I × I → ℂ) (z : I × I → ℂ) / 2 =
        star ((w p : I × I → ℂ) (k,l)) := by
    have hu : u = (Pi.single k 1 : I → ℂ) := by funext a; simp [u,Pi.single_apply]
    have hv : v = (Pi.single l 1 : I → ℂ) := by funext a; simp [v,Pi.single_apply]
    change coordinateHermitianPairing (w p : I × I → ℂ) (coordinateWedge u v) / 2 = _
    rw [hu,hv]
    exact skew_pairing_with_two_coordinate_axes (w p) k l
  have h := congrArg (fun q : skewCoordinateSubspace I => (q : I × I → ℂ) (i,j))
    (skew_coordinate_basis_reconstruction w hw hspan hpair z)
  change ((∑ p, (coordinateHermitianPairing (w p : I × I → ℂ) (z : I × I → ℂ)/2) • w p :
    skewCoordinateSubspace I) : I × I → ℂ) (i,j) = coordinateWedge u v (i,j) at h
  simp only [he,Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  change (∑ p, star ((w p : I × I → ℂ) (k,l)) * (w p : I × I → ℂ) (i,j)) = coordinateWedge u v (i,j) at h
  change (∑ p, (w p : I × I → ℂ) (i,j)*star ((w p : I × I → ℂ) (k,l))) = coordinateWedge u v (i,j)
  rw [← h]
  apply Finset.sum_congr rfl
  intro p _
  exact mul_comm _ _

#print axioms skew_coordinate_completeness_entries
end PPTRank
