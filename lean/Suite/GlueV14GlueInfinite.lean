import Suite.GlueV14Directions
import Suite.GlueV12Complete

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators Kronecker
set_option maxHeartbeats 600000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false

section generic
variable {J K J' K' : Type}
variable [Fintype J] [Fintype K] [Fintype J'] [Fintype K']
variable [DecidableEq J] [DecidableEq K] [DecidableEq J'] [DecidableEq K']

theorem localCongr_pt_infinite (A : Matrix J' J ℂ) (B : Matrix K' K ℂ)
    (Ai : Matrix J J' ℂ) (Bi : Matrix K K' ℂ) (hA : Ai*A=1) (hB : Bi*B=1)
    (X : Matrix (J × K) (J × K) ℂ) (h : (tensorDirections (localPT X)).Infinite) :
    (tensorDirections (localPT (localCongr A B X))).Infinite := by
  rw [localPT_congr]
  have hh : Ai.map star * A.map star = 1 := by
    change Ai.map (starRingEnd ℂ) * A.map (starRingEnd ℂ) = 1
    rw [← Matrix.map_mul,hA]
    exact Matrix.map_one (starRingEnd ℂ) (map_zero (starRingEnd ℂ)) (map_one (starRingEnd ℂ))
  exact tensorDirections_relabel _ _ (Ai.map star) Bi hh hB _ h

end generic
section rectangular
variable {A₁ A₂ B₁ B₂ : Type}
variable [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
variable [DecidableEq A₁] [DecidableEq A₂] [DecidableEq B₁] [DecidableEq B₂]
local notation "M₁" => Matrix (Option A₁ × Option B₁) (Option A₁ × Option B₁) ℂ
local notation "M₂" => Matrix (Option A₂ × Option B₂) (Option A₂ × Option B₂) ℂ
local notation "M₀" => M A₁ A₂ B₁ B₂

theorem tensorDirections_scaled {X : M₀} {c : ℂ} (h : c ≠ 0) :
    tensorDirections (c • X) = tensorDirections X := by
  unfold tensorDirections
  change {S | ∃ a b, tensorVec a b ≠ 0 ∧ tensorVec a b ∈ ran (c • X) ∧ _} =
    {S | ∃ a b, tensorVec a b ≠ 0 ∧ tensorVec a b ∈ ran X ∧ _}
  rw [ran_smul_of_ne_zero h]

/-- The same actual glued output with the expected four ranks also
has infinitely many distinct product directions in each orientation. -/
theorem glue_arbitrary_products_infinite
    (X₁ : M₁) (X₂ : M₂)
    (h₁ : X₁.PosSemidef) (h₁t : (localPT X₁).PosSemidef) (e₁ : localExtreme X₁)
    (h₂ : X₂.PosSemidef) (h₂t : (localPT X₂).PosSemidef) (e₂ : localExtreme X₂)
    (r₁ : 1 < X₁.rank) (r₂ : 1 < X₂.rank)
    (l₁ : (marginalL X₁).PosDef) (m₁ : (marginalR X₁).PosDef)
    (l₂ : (marginalL X₂).PosDef) (m₂ : (marginalR X₂).PosDef)
    (inf₁ : (tensorDirections (localPT X₁)).Infinite)
    (inf₂ : (tensorDirections (localPT X₂)).Infinite)
    (a₁ : Option A₁ → ℂ) (b₁ : Option B₁ → ℂ)
    (a₂ : Option A₂ → ℂ) (b₂ : Option B₂ → ℂ)
    (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0)
    (p₁ : tensorVec a₁ b₁ ∈ LinearMap.range X₁.mulVecLin)
    (p₂ : tensorVec a₂ b₂ ∈ LinearMap.range X₂.mulVecLin) :
    ∃ R : M₀, R.PosSemidef ∧ (aft R).PosSemidef ∧ R ≠ 0 ∧ coneExtreme R ∧
      R.rank = X₁.rank+(localPT X₂).rank-1 ∧
      (aft R).rank = (localPT X₁).rank+X₂.rank-1 ∧
      (marginalL R).rank = Fintype.card A₁+Fintype.card A₂+1 ∧
      (marginalR R).rank = Fintype.card B₁+Fintype.card B₂+1 ∧
      (tensorDirections R).Infinite ∧ (tensorDirections (aft R)).Infinite := by
  obtain ⟨A1,Ai1,B1,Bi1,hA1,hAi1,hB1,hBi1,q₁,q₁t,E₁,b1l,b1r,pr₁⟩ :=
    place_product_on_axes X₁ h₁ h₁t e₁ a₁ b₁ ha₁ hb₁ p₁ none none
  obtain ⟨A2,Ai2,B2,Bi2,hA2,hAi2,hB2,hBi2,q₂,q₂t,E₂,b2l,b2r,pr₂⟩ :=
    place_product_on_axes X₂ h₂ h₂t e₂ a₂ b₂ ha₂ hb₂ p₂ none none
  let Z₁ := localCongr A1 B1 X₁
  let Z₂ := localCongr A2 B2 X₂
  let E1 : Matrix (Part A₁ A₂) (Option A₁) ℂ := embeddingMatrix entryLeft
  let F1 : Matrix (Part B₁ B₂) (Option B₁) ℂ := embeddingMatrix entryLeft
  let E2 : Matrix (Part A₁ A₂) (Option A₂) ℂ := embeddingMatrix entryRight
  let F2 : Matrix (Part B₁ B₂) (Option B₂) ℂ := embeddingMatrix entryRight
  let Y₁ : M₀ := localCongr E1 F1 Z₁
  let Y₂ : M₀ := localCongr E2 F2 Z₂
  have I₁ := localCongr_pt_infinite A1 B1 Ai1 Bi1 hAi1 hBi1 X₁ inf₁
  have I₂ := localCongr_pt_infinite A2 B2 Ai2 Bi2 hAi2 hBi2 X₂ inf₂
  have J₁ : (tensorDirections (aft Y₁)).Infinite :=
    localCongr_pt_infinite E1 F1 E1ᴴ F1ᴴ (embedding_adj _) (embedding_adj _) Z₁ I₁
  have J₂ : (tensorDirections (aft Y₂)).Infinite :=
    localCongr_pt_infinite E2 F2 E2ᴴ F2ᴴ (embedding_adj _) (embedding_adj _) Z₂ I₂
  have L₁ := localCongr_full_marginalL h₁ l₁ A1 Ai1 B1 Bi1 hA1 hBi1
  have R₁ := localCongr_full_marginalR h₁ m₁ A1 Ai1 B1 Bi1 hAi1 hB1
  have L₂ := localCongr_full_marginalL h₂ l₂ A2 Ai2 B2 Bi2 hA2 hBi2
  have R₂ := localCongr_full_marginalR h₂ m₂ A2 Ai2 B2 Bi2 hAi2 hB2
  obtain ⟨hy1,hy1t,ey1,yl1,yr1,rc1,py1,ly1,my1⟩ :=
    embed_rect_seed false (entryLeft : Option A₁ ↪ Part A₁ A₂)
      (entryLeft : Option B₁ ↪ Part B₁ B₂) entryLeft_range entryLeft_range
      none none rfl rfl Z₁ q₁ q₁t E₁ pr₁ L₁ R₁
  obtain ⟨hy2,hy2t,ey2,yl2,yr2,rc2,py2,ly2,my2⟩ :=
    embed_rect_seed true (entryRight : Option A₂ ↪ Part A₁ A₂)
      (entryRight : Option B₂ ↪ Part B₁ B₂) entryRight_range entryRight_range
      none none rfl rfl Z₂ q₂ q₂t E₂ pr₂ L₂ R₂
  have global1 : Y₁.rank=X₁.rank := yl1.trans b1l
  have global2 : Y₂.rank=X₂.rank := yl2.trans b2l
  have partial1 : (aft Y₁).rank=(localPT X₁).rank := yr1.trans b1r
  have partial2 : (aft Y₂).rank=(localPT X₂).rank := yr2.trans b2r
  have small1 : 1 < Y₁.rank := global1.symm ▸ r₁
  have small2 : 1 < Y₂.rank := global2.symm ▸ r₂
  obtain ⟨d₁,dp₁,N₁⟩ := exists_normalized_coordinate_seed hy1 hy1t rc1 py1
    (rigid_of_coneExtreme hy1 hy1t ey1) small1
  obtain ⟨d₂,dp₂,N₂⟩ := exists_normalized_coordinate_seed hy2 hy2t rc2 py2
    (rigid_of_coneExtreme hy2 hy2t ey2) small2
  have n₁ : (d₁:ℂ) ≠ 0 := by exact_mod_cast dp₁.ne'
  have n₂ : (d₂:ℂ) ≠ 0 := by exact_mod_cast dp₂.ne'
  obtain ⟨ps,pst,ne,br,bt,ex⟩ := normalized_gluing N₁ N₂
  obtain ⟨ld,rd⟩ := full_local_ranks_glued N₁ N₂
    (fullLocal_smul n₁ (fullLocal_of_principal rc1 ly1 my1))
    (fullLocal_smul n₂ (fullLocal_of_principal rc2 ly2 my2))
  have new1 : (tensorDirections (aft ((d₁:ℂ) • Y₁))).Infinite := by
    rw [aft_smul,tensorDirections_scaled n₁]
    exact J₁
  have new2 : (tensorDirections (aft ((d₂:ℂ) • Y₂))).Infinite := by
    rw [aft_smul,tensorDirections_scaled n₂]
    exact J₂
  obtain ⟨fin1,fin2⟩ := glue_retains_infinite_products N₁ N₂ new1 new2
  rw [aft_smul,rank_smul_ne_zero n₁,rank_smul_ne_zero n₂,global1,partial2] at br
  rw [aft_smul,rank_smul_ne_zero n₁,rank_smul_ne_zero n₂,partial1,global2] at bt
  exact ⟨_,ps,pst,ne,ex,br,bt,ld,rd,fin1,fin2⟩

#print axioms glue_arbitrary_products_infinite
end rectangular
end LeanSuite.GlueV10
