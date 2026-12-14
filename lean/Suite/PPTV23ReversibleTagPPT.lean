import Suite.PPTV23ReversibleStrictMarked

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ
local notation "C" => Matrix (A×A) (A×A) ℂ
local notation "L" => M→ₗ[ℂ]M
local notation "J" => PPTChoi.choi

def walkIdentityUnmarked (a : I→I→ℝ) (P : I→I→L) (i j : I) : L :=
  (a i j:ℂ)•LinearMap.id+P i j

def walkTaggedPPTPart (a : I→I→ℝ) (P : I→I→L) : ℕ→I→I→L
  | 0, _, _ => 0
  | n+1, i, j => ∑ k,(walkIdentityUnmarked a P k j).comp (walkTaggedPPTPart a P n i k) +
      ∑ k,(pathMass a n i k:ℂ)•P k j

theorem walk_split_identity_tagged (a : I→I→ℝ) (P : I→I→L)
    (n : ℕ) (i j : I) :
    stepPathBlocks (walkIdentityUnmarked a P) n i j =
      (pathMass a n i j:ℂ)•LinearMap.id+walkTaggedPPTPart a P n i j := by
  induction n generalizing j with
  | zero => by_cases h : i=j <;> simp [stepPathBlocks,pathMass,walkTaggedPPTPart,h]
  | succ n ih =>
    simp only [stepPathBlocks,ih,walkTaggedPPTPart,pathMass,Complex.ofReal_sum,Complex.ofReal_mul,
      Finset.sum_smul,LinearMap.comp_add,LinearMap.comp_smul,LinearMap.comp_id,walkIdentityUnmarked,
      smul_add,smul_smul]
    simp only [Finset.sum_add_distrib]
    have r : ∀ k, (pathMass a n i k:ℂ)*(a k j:ℂ)=(a k j:ℂ)*(pathMass a n i k:ℂ) := fun _ => mul_comm _ _
    simp_rw [r]
    abel

theorem walk_tagged_PPT (a : I→I→ℝ) (P : I→I→L) (ap : ∀ i j,0≤a i j)
    (p : ∀ i j,(J (P i j)).PosSemidef ∧ (ptWord (J (P i j))).PosSemidef)
    (n : ℕ) (i j : I) :
    (J (walkTaggedPPTPart a P n i j)).PosSemidef ∧
    (ptWord (J (walkTaggedPPTPart a P n i j))).PosSemidef := by
  have cp (i j : I) : (J (walkIdentityUnmarked a P i j)).PosSemidef := by
    rw [walkIdentityUnmarked,choi_add_linear,choi_smul_linear]
    exact (LeanSuite.GlueV10.real_smul_psd _ (ap i j) (mapPower0_choi_psd _ (p i j).1 0)).add (p i j).1
  induction n generalizing j with
  | zero =>
    rw [walkTaggedPPTPart,choi_linear_zero]
    exact ⟨Matrix.PosSemidef.zero,Matrix.PosSemidef.zero⟩
  | succ n ih =>
    simp only [walkTaggedPPTPart,choi_add_linear,ptWord_add]
    change ((ChoiLinear (∑ k,(walkIdentityUnmarked a P k j).comp (walkTaggedPPTPart a P n i k)))+
      (ChoiLinear (∑ k,(pathMass a n i k:ℂ)•P k j))).PosSemidef ∧
      (wordVarianceTranspose (ChoiLinear (∑ k,(walkIdentityUnmarked a P k j).comp (walkTaggedPPTPart a P n i k)))+
      wordVarianceTranspose (ChoiLinear (∑ k,(pathMass a n i k:ℂ)•P k j))).PosSemidef
    simp only [map_sum]
    constructor
    · apply Matrix.PosSemidef.add <;> apply matrix_sum_psd_local <;> intro k _
      · change (J ((walkIdentityUnmarked a P k j).comp (walkTaggedPPTPart a P n i k))).PosSemidef
        rw [entryContract_from_Choi]
        exact entryContract_psd _ _ (ih k).1 (cp k j)
      · change (J ((pathMass a n i k:ℂ)•P k j)).PosSemidef
        rw [choi_smul_linear]
        exact LeanSuite.GlueV10.real_smul_psd _
          (resetPathMass_nonneg a (fun _ _ => 0) ap (by simp) n i k).1 (p k j).1
    · apply Matrix.PosSemidef.add <;> apply matrix_sum_psd_local <;> intro k _
      · exact composition_earlier_PPT _ _ (ih k).2 (cp k j)
      · change (ptWord (J ((pathMass a n i k:ℂ)•P k j))).PosSemidef
        rw [choi_smul_linear,ptWord_smul]
        exact LeanSuite.GlueV10.real_smul_psd _
          (resetPathMass_nonneg a (fun _ _ => 0) ap (by simp) n i k).1 (p k j).2

#print axioms walk_split_identity_tagged
#print axioms walk_tagged_PPT
end
end LeanSuite.PPTSlot
