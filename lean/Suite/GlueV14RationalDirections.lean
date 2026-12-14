import Suite.GlueV14GlueInfinite
import Suite.GlueV13RatComplete
import Suite.GlueV14RatPlaceInfinite

namespace LeanSuite.GlueV10
open scoped Matrix ComplexOrder BigOperators Kronecker
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false
local notation "cq" => Rat.castHom ℂ

section rectangle
variable {A₁ A₂ B₁ B₂ : Type}
variable [Fintype A₁] [Fintype A₂] [Fintype B₁] [Fintype B₂]
variable [DecidableEq A₁] [DecidableEq A₂] [DecidableEq B₁] [DecidableEq B₂]
local notation "Q₁" => Matrix (Option A₁×Option B₁) (Option A₁×Option B₁) ℚ
local notation "Q₂" => Matrix (Option A₂×Option B₂) (Option A₂×Option B₂) ℚ
local notation "Q₀" => Matrix (Coord A₁ A₂ B₁ B₂) (Coord A₁ A₂ B₁ B₂) ℚ

/-- One and the same rational glued witness has the exact ranks,
full complex extremality, and infinitely many product directions in
both orientations. -/
theorem rat_glue_arbitrary_products_infinite (X₁ : Q₁) (X₂ : Q₂)
    (h₁ : (X₁.map cq).PosSemidef) (h₁t : (localPT (X₁.map cq)).PosSemidef) (e₁ : localExtreme (X₁.map cq))
    (h₂ : (X₂.map cq).PosSemidef) (h₂t : (localPT (X₂.map cq)).PosSemidef) (e₂ : localExtreme (X₂.map cq))
    (r₁ : 1<(X₁.map cq).rank) (r₂ : 1<(X₂.map cq).rank)
    (l₁ : (marginalL (X₁.map cq)).PosDef) (m₁ : (marginalR (X₁.map cq)).PosDef)
    (l₂ : (marginalL (X₂.map cq)).PosDef) (m₂ : (marginalR (X₂.map cq)).PosDef)
    (I₁ : (tensorDirections (localPT (X₁.map cq))).Infinite)
    (I₂ : (tensorDirections (localPT (X₂.map cq))).Infinite)
    (a₁ : Option A₁→ℚ) (b₁ : Option B₁→ℚ) (a₂ : Option A₂→ℚ) (b₂ : Option B₂→ℚ)
    (ha₁ : a₁≠0) (hb₁ : b₁≠0) (ha₂ : a₂≠0) (hb₂ : b₂≠0)
    (p₁ : tensorVec (fun k=>(a₁ k:ℂ)) (fun k=>(b₁ k:ℂ))∈LinearMap.range (X₁.map cq).mulVecLin)
    (p₂ : tensorVec (fun k=>(a₂ k:ℂ)) (fun k=>(b₂ k:ℂ))∈LinearMap.range (X₂.map cq).mulVecLin) :
    ∃ W : Q₀,
      let R := W.map cq
      R.PosSemidef ∧ (aft R).PosSemidef ∧ R≠0 ∧ coneExtreme R ∧
      R.rank=(X₁.map cq).rank+(localPT (X₂.map cq)).rank-1 ∧
      (aft R).rank=(localPT (X₁.map cq)).rank+(X₂.map cq).rank-1 ∧
      (marginalL R).rank=Fintype.card A₁+Fintype.card A₂+1 ∧
      (marginalR R).rank=Fintype.card B₁+Fintype.card B₂+1 ∧
      (tensorDirections R).Infinite ∧ (tensorDirections (aft R)).Infinite := by
  obtain ⟨Z₁,q₁,q₁t,E₁,b1l,b1r,L₁,R₁,pr₁,J₁⟩ :=
    rat_place_product_infinite X₁ h₁ h₁t e₁ l₁ m₁ a₁ b₁ ha₁ hb₁ p₁ I₁ none none
  obtain ⟨Z₂,q₂,q₂t,E₂,b2l,b2r,L₂,R₂,pr₂,J₂⟩ :=
    rat_place_product_infinite X₂ h₂ h₂t e₂ l₂ m₂ a₂ b₂ ha₂ hb₂ p₂ I₂ none none
  let eL : Option A₁ ↪ Part A₁ A₂ := entryLeft
  let eR : Option A₂ ↪ Part A₁ A₂ := entryRight
  let fL : Option B₁ ↪ Part B₁ B₂ := entryLeft
  let fR : Option B₂ ↪ Part B₁ B₂ := entryRight
  let Y₁ : Q₀ := localCongrRat (embeddingRat eL) (embeddingRat fL) Z₁
  let Y₂ : Q₀ := localCongrRat (embeddingRat eR) (embeddingRat fR) Z₂
  have hY₁ : Y₁.map cq=localCongr (embeddingMatrix eL) (embeddingMatrix fL) (Z₁.map cq) := by
    dsimp only [Y₁]
    rw [rat_cast_congr,rat_cast_emb,rat_cast_emb]
  have hY₂ : Y₂.map cq=localCongr (embeddingMatrix eR) (embeddingMatrix fR) (Z₂.map cq) := by
    dsimp only [Y₂]
    rw [rat_cast_congr,rat_cast_emb,rat_cast_emb]
  have inf₁ : (tensorDirections (aft (Y₁.map cq))).Infinite := by
    rw [hY₁]
    exact localCongr_pt_infinite _ _ (embeddingMatrix eL)ᴴ (embeddingMatrix fL)ᴴ
      (embedding_adj _) (embedding_adj _) _ J₁
  have inf₂ : (tensorDirections (aft (Y₂.map cq))).Infinite := by
    rw [hY₂]
    exact localCongr_pt_infinite _ _ (embeddingMatrix eR)ᴴ (embeddingMatrix fR)ᴴ
      (embedding_adj _) (embedding_adj _) _ J₂
  obtain ⟨hy1,hy1t,ey1,yl1,yr1,rc1,py1,ly1,my1⟩ :=
    embed_rect_seed false eL fL entryLeft_range entryLeft_range none none rfl rfl
      (Z₁.map cq) q₁ q₁t E₁ pr₁ L₁ R₁
  obtain ⟨hy2,hy2t,ey2,yl2,yr2,rc2,py2,ly2,my2⟩ :=
    embed_rect_seed true eR fR entryRight_range entryRight_range none none rfl rfl
      (Z₂.map cq) q₂ q₂t E₂ pr₂ L₂ R₂
  rw [←hY₁] at hy1 hy1t ey1 yl1 yr1 rc1 py1 ly1 my1
  rw [←hY₂] at hy2 hy2t ey2 yl2 yr2 rc2 py2 ly2 my2
  have global1 : (Y₁.map cq).rank=(X₁.map cq).rank := yl1.trans b1l
  have global2 : (Y₂.map cq).rank=(X₂.map cq).rank := yl2.trans b2l
  have partial1 : (aft (Y₁.map cq)).rank=(localPT (X₁.map cq)).rank := yr1.trans b1r
  have partial2 : (aft (Y₂.map cq)).rank=(localPT (X₂.map cq)).rank := yr2.trans b2r
  obtain ⟨a,ap,N₁⟩:=rational_normalized_coordinate_seed Y₁ false hy1 hy1t rc1 py1 ey1 (global1.symm ▸ r₁)
  obtain ⟨b,bp,N₂⟩:=rational_normalized_coordinate_seed Y₂ true hy2 hy2t rc2 py2 ey2 (global2.symm ▸ r₂)
  have a0 : (a:ℂ)≠0 := by exact_mod_cast ap.ne'
  have b0 : (b:ℂ)≠0 := by exact_mod_cast bp.ne'
  obtain ⟨ps,pst,ne,R1,R2,extreme⟩:=normalized_gluing N₁ N₂
  obtain ⟨L,R⟩:=full_local_ranks_glued N₁ N₂
    (fullLocal_smul a0 (fullLocal_of_principal rc1 ly1 my1))
    (fullLocal_smul b0 (fullLocal_of_principal rc2 ly2 my2))
  have Ainf : (tensorDirections (aft ((a:ℂ)•castM Y₁))).Infinite := by
    rw [aft_smul,tensorDirections_scaled a0]
    exact inf₁
  have Binf : (tensorDirections (aft ((b:ℂ)•castM Y₂))).Infinite := by
    rw [aft_smul,tensorDirections_scaled b0]
    exact inf₂
  obtain ⟨D1,D2⟩:=glue_retains_infinite_products N₁ N₂ Ainf Binf
  rw [aft_smul,rank_smul_ne_zero a0,rank_smul_ne_zero b0] at R1 R2
  change (castM Y₁).rank=(X₁.map cq).rank at global1
  change (castM Y₂).rank=(X₂.map cq).rank at global2
  change (aft (castM Y₁)).rank=(localPT (X₁.map cq)).rank at partial1
  change (aft (castM Y₂)).rank=(localPT (X₂.map cq)).rank at partial2
  rw [global1,partial2] at R1
  rw [partial1,global2] at R2
  refine ⟨a•Y₁+b•ratAft Y₂-ratProjector,?_⟩
  dsimp only
  have ER : (a•Y₁+b•ratAft Y₂-ratProjector).map cq=
      glue ((a:ℂ)•castM Y₁) ((b:ℂ)•castM Y₂) :=
    cast_rational_glue Y₁ Y₂ a b
  rw [ER]
  exact ⟨ps,pst,ne,extreme,R1,R2,L,R,D1,D2⟩

#print axioms rat_glue_arbitrary_products_infinite
end rectangle
end LeanSuite.GlueV10
