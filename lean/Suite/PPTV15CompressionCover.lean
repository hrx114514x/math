import Suite.PPTV15RationalCompressionCoordinates

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators
noncomputable section
variable {A D I B : Type} [Fintype A] [Fintype D] [DecidableEq A] [DecidableEq D]

/-- The exact product-space cover survives the genuine rational
non-isometric coordinate compression, with no claim that arbitrary
comaps commute with suprema. The fixed left inverse is used only on
the part of the ambient space contained in its range. -/
theorem exact_cover_compress (E : Matrix D A ℚ)
    (he : Function.Injective (fun z : A→ℚ => E*ᵥ z))
    (U : I→Submodule ℂ (D→ℂ))
    (hU : ∀ i u, u∈U i → ∃ z, cplxRatBasis E*ᵥz=u)
    (a : A→ℂ) (P : I→(B→ℂ)→(B→ℂ))
    (cover : ∀ y : B→ℂ, y≠0 → cplxRatBasis E*ᵥa∈⨆ i,⨆ (_ : P i y≠0),U i) :
    ∀ y : B→ℂ, y≠0 →
      a∈⨆ i,⨆ (_ : P i y≠0),(U i).comap (cplxRatBasis E).mulVecLin := by
  intro y hy
  let L := (cplxRatBasis (rationalCompressionInverse E)).mulVecLin
  have e (x : A→ℂ) : L (cplxRatBasis E*ᵥx)=x := by
    change cplxRatBasis (rationalCompressionInverse E)*ᵥ(cplxRatBasis E*ᵥx)=x
    rw [Matrix.mulVec_mulVec,rationalCompressionInverse_left E he,Matrix.one_mulVec]
  have hm (i : I) : (U i).map L ≤ (U i).comap (cplxRatBasis E).mulVecLin := by
    rintro b ⟨x,hx,rfl⟩
    obtain ⟨z,hz⟩ := hU i x hx
    change cplxRatBasis E*ᵥ(L x)∈U i
    rw [← hz,e,hz]
    exact hx
  have hx : L (cplxRatBasis E*ᵥa) ∈ (⨆ i,⨆ (_ : P i y≠0),U i).map L :=
    ⟨_,cover y hy,rfl⟩
  simp_rw [Submodule.map_iSup] at hx
  rw [e] at hx
  exact (iSup_mono fun i => iSup_mono fun h => hm i) hx

#print axioms exact_cover_compress
end
end LeanSuite.PPTSlot
