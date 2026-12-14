import Suite.PPTV15BistochChoiSum
import Suite.PPTV15ChoiAssociative

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
variable (H : I→Type) [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)]
local notation "K" => (Σ i,H i)
abbrev DependentBlockMaps (H : I→Type) := ∀ i j, Matrix (H i) (H i) ℂ→ₗ[ℂ]Matrix (H j) (H j) ℂ
local notation "Maps" => DependentBlockMaps H

/-- Actual block map at positive path length n+1, allowing distinct
dimensions at each intermediate block. -/
def dependentBlockPow (G : Maps) : ℕ→Maps
  | 0 => G
  | n+1 => fun i j => ∑ l,(G l j).comp (dependentBlockPow G n i l)

theorem assembled_comp_dependentBlock (G F : Maps) :
    (assembledBlockLinearMap H G).comp (assembledBlockLinearMap H F)=
      assembledBlockLinearMap H (fun i j => ∑ l,(G l j).comp (F i l)) := by
  apply LinearMap.ext
  intro X
  ext p q
  by_cases h : p.1=q.1
  · rcases p with ⟨j,p⟩
    rcases q with ⟨j',q⟩
    change j=j' at h
    subst j'
    change (diagonalMatrixBlock H (assembledBlockLinearMap H G (assembledBlockLinearMap H F X)) j) p q =
      (diagonalMatrixBlock H (assembledBlockLinearMap H (fun i j => ∑ l,(G l j).comp (F i l)) X) j) p q
    change (diagonalMatrixBlock H (assembledBlockChannel H G (assembledBlockChannel H F X)) j) p q = _
    simp only [assembledBlockLinearMap,LinearMap.coe_mk,AddHom.coe_mk,diagonal_assembled,LinearMap.sum_apply,LinearMap.comp_apply,map_sum,Matrix.sum_apply]
    exact Finset.sum_comm
  · simp [assembledBlockLinearMap,assembledBlockChannel,LinearMap.comp_apply,h]

def iterPositive {Z : Type} (G : Matrix Z Z ℂ→ₗ[ℂ]Matrix Z Z ℂ) : ℕ→Matrix Z Z ℂ→ₗ[ℂ]Matrix Z Z ℂ
  | 0 => G
  | n+1 => G.comp (iterPositive G n)

theorem assembled_positive_power (G : Maps) (n : ℕ) :
    iterPositive (assembledBlockLinearMap H G) n = assembledBlockLinearMap H (dependentBlockPow H G n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterPositive,ih,assembled_comp_dependentBlock,dependentBlockPow]

/-- Actual finite Choi path recurrence on typed blocks. -/
theorem dependentBlockPow_choi_succ (G : Maps) (n : ℕ) (i j : I) :
    PPTChoi.choi (dependentBlockPow H G (n+1) i j)=
      ∑ l, entryContract (PPTChoi.choi (dependentBlockPow H G n i l)) (PPTChoi.choi (G l j)) := by
  rw [dependentBlockPow]
  simp_rw [← entryContract_from_Choi]
  ext a b
  simp [PPTChoi.choi,LinearMap.sum_apply,Matrix.sum_apply]

#print axioms assembled_positive_power
#print axioms dependentBlockPow_choi_succ
end
end LeanSuite.PPTSlot
