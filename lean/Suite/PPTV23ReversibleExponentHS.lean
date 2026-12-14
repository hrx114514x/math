import Suite.PPTV23ReversibleExponentSemigroup

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Matrix.L2OpNorm
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K]
local notation "M" => Matrix K K ℂ
local notation "E" => M→ₗ[ℂ]M
local notation "C" => Matrix (K×K) (K×K) ℂ

theorem superMatrix_hermitian_selfAdjoint (F : E) (h : (superMatrix F).IsHermitian) :
    HSSelfAdjoint F := by
  apply choi_hsSymmetric_selfAdjoint
  ext p q
  change star (F (Matrix.stdBasisMatrix p.2 q.2 1) p.1 q.1) =
    F (Matrix.stdBasisMatrix p.1 q.1 1) p.2 q.2
  rw [← superMatrix_entry_basis F (p.1,q.1) (p.2,q.2),
    ← superMatrix_entry_basis F (p.2,q.2) (p.1,q.1)]
  exact congrFun (congrFun h (p.2,q.2)) (p.1,q.1)

theorem expGenerator_hsSelfAdjoint (L : E) (h : HSSelfAdjoint L) (t : ℝ) :
    HSSelfAdjoint (expGenerator L t) := by
  apply superMatrix_hermitian_selfAdjoint
  rw [expGenerator,AlgEquiv.apply_symm_apply]
  have scaled : (t•superMatrix L).IsHermitian := by
    have hL := superMatrix_selfAdjoint_hermitian L h
    change (((t:ℂ)•superMatrix L):C).IsHermitian
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul,(show (superMatrix L)ᴴ=superMatrix L from hL)]
    simp
  change star (NormedSpace.exp ℝ (t•superMatrix L)) = _
  rw [NormedSpace.star_exp,show star (t•superMatrix L)=t•superMatrix L from scaled]


#print axioms expGenerator_hsSelfAdjoint
end
end LeanSuite.PPTSlot
