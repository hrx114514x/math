import Suite.GlueV12SeedEmbed
import Suite.GlueV12FullTransport

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators Kronecker
set_option maxHeartbeats 600000
set_option maxRecDepth 3500
set_option linter.unusedSectionVars false
variable {A₁ A₂ B₁ B₂ : Type}
variable [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
variable [DecidableEq A₁] [DecidableEq A₂] [DecidableEq B₁] [DecidableEq B₂]
local notation "M₁" => Matrix (Option A₁ × Option B₁) (Option A₁ × Option B₁) ℂ
local notation "M₂" => Matrix (Option A₂ × Option B₂) (Option A₂ × Option B₂) ℂ
local notation "M₀" => M A₁ A₂ B₁ B₂
local notation "P₀" => commonProjector

/-- The original gluing operation from arbitrary chosen nonzero product
vectors in the two seed ranges. The Option coordinate presentations
simply designate one basis position per party, without constraining the
two input matrices or the chosen product vectors. The proof constructs
the local congruences, places the seeds on disjoint rectangles, supplies
the two maximal-subtraction normalizations, then verifies actual cone
extremality and exact global and local ranks. -/
theorem glue_arbitrary_products
    (X₁ : M₁) (X₂ : M₂)
    (h₁ : X₁.PosSemidef) (h₁t : (localPT X₁).PosSemidef) (e₁ : localExtreme X₁)
    (h₂ : X₂.PosSemidef) (h₂t : (localPT X₂).PosSemidef) (e₂ : localExtreme X₂)
    (r₁ : 1 < X₁.rank) (r₂ : 1 < X₂.rank)
    (l₁ : (marginalL X₁).PosDef) (m₁ : (marginalR X₁).PosDef)
    (l₂ : (marginalL X₂).PosDef) (m₂ : (marginalR X₂).PosDef)
    (a₁ : Option A₁ → ℂ) (b₁ : Option B₁ → ℂ)
    (a₂ : Option A₂ → ℂ) (b₂ : Option B₂ → ℂ)
    (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0)
    (p₁ : tensorVec a₁ b₁ ∈ LinearMap.range X₁.mulVecLin)
    (p₂ : tensorVec a₂ b₂ ∈ LinearMap.range X₂.mulVecLin) :
    ∃ Y₁ Y₂ : M₀, matRect false Y₁ ∧ matRect true Y₂ ∧
      Y₁.rank = X₁.rank ∧ (aft Y₁).rank = (localPT X₁).rank ∧
      Y₂.rank = X₂.rank ∧ (aft Y₂).rank = (localPT X₂).rank ∧
      ∃ d₁ d₂ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧
      let R : M₀ := (d₁:ℂ) • Y₁ + (d₂:ℂ) • aft Y₂ - P₀
      R.PosSemidef ∧ (aft R).PosSemidef ∧ R ≠ 0 ∧ coneExtreme R ∧
      R.rank = X₁.rank+(localPT X₂).rank-1 ∧
      (aft R).rank = (localPT X₁).rank+X₂.rank-1 ∧
      (marginalL R).rank = Fintype.card A₁+Fintype.card A₂+1 ∧
      (marginalR R).rank = Fintype.card B₁+Fintype.card B₂+1 := by
  classical
  obtain ⟨A1,Ai1,B1,Bi1,hA1,hAi1,hB1,hBi1,q₁,q₁t,E₁,b1l,b1r,pr₁⟩ :=
    place_product_on_axes X₁ h₁ h₁t e₁ a₁ b₁ ha₁ hb₁ p₁ none none
  obtain ⟨A2,Ai2,B2,Bi2,hA2,hAi2,hB2,hBi2,q₂,q₂t,E₂,b2l,b2r,pr₂⟩ :=
    place_product_on_axes X₂ h₂ h₂t e₂ a₂ b₂ ha₂ hb₂ p₂ none none
  let Z₁ := localCongr A1 B1 X₁
  let Z₂ := localCongr A2 B2 X₂
  let Y₁ : M₀ := localCongr (embeddingMatrix entryLeft) (embeddingMatrix entryLeft) Z₁
  let Y₂ : M₀ := localCongr (embeddingMatrix entryRight) (embeddingMatrix entryRight) Z₂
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
  obtain ⟨d₁,d₂,d1p,d2p,ps,pst,ne,ex,br,bt,ld,rd⟩ :=
    actual_coordinate_gluing hy1 hy1t hy2 hy2t rc1 rc2 ey1 ey2 py1 py2 small1 small2 ly1 my1 ly2 my2
  change Matrix.rank _ = Y₁.rank + (aft Y₂).rank - 1 at br
  change Matrix.rank _ = (aft Y₁).rank + Y₂.rank - 1 at bt
  rw [global1,partial2] at br
  rw [partial1,global2] at bt
  exact ⟨Y₁,Y₂,rc1,rc2,global1,partial1,global2,partial2,d₁,d₂,d1p,d2p,ps,pst,ne,ex,br,bt,ld,rd⟩

#print axioms glue_arbitrary_products
end LeanSuite.GlueV10
