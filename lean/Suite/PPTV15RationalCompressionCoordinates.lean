import Suite.PPTV15RationalRestoredGeometry
import Suite.PPTV15CompressionPairTransfer

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators ComplexOrder
noncomputable section
variable {D J : Type} [Fintype D] [Fintype J] [DecidableEq D] [DecidableEq J]

def rationalCompressionInverse (E : Matrix D J ℚ) : Matrix J D ℚ := (Eᵀ*E)⁻¹*Eᵀ

theorem rationalCompressionInverse_left (E : Matrix D J ℚ)
    (he : Function.Injective (fun z : J→ℚ => E*ᵥz)) :
    cplxRatBasis (rationalCompressionInverse E)*cplxRatBasis E=1 := by
  have r : rationalCompressionInverse E*E=1 := by
    rw [rationalCompressionInverse,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (rationalGram_invertible_of_injective E he)]
  change (rationalCompressionInverse E).map (Rat.castHom ℂ)*E.map (Rat.castHom ℂ)=_
  rw [← rat_map_mul_rect,r]
  simp

/-- Coordinate retrieval for the actual non-isometric rational basis
matrix. This simultaneously transports rationality and the exact
cover on all complex vectors, not only rational vectors. -/
theorem rational_compression_coordinate_space (E : Matrix D J ℚ)
    (he : Function.Injective (fun z : J→ℚ => E*ᵥz)) (U : Submodule ℂ (D→ℂ))
    (hU : RationalColumnSpan U) (hRange : ∀ u∈U, ∃ z, cplxRatBasis E*ᵥz=u) :
    RationalColumnSpan (U.comap (cplxRatBasis E).mulVecLin) := by
  obtain ⟨n,F,hF⟩ := hU
  let B := rationalCompressionInverse E
  let K : Matrix J (Fin n) ℚ := B*F
  have lineq (z : J→ℂ) : cplxRatBasis B*ᵥ(cplxRatBasis E*ᵥz)=z := by
    rw [Matrix.mulVec_mulVec,rationalCompressionInverse_left E he,Matrix.one_mulVec]
  have e (v : Fin n→ℂ) : cplxRatBasis K*ᵥv=cplxRatBasis B*ᵥ(cplxRatBasis F*ᵥv) := by
    rw [Matrix.mulVec_mulVec]
    change ((B*F).map (Rat.castHom ℂ))*ᵥv=(B.map (Rat.castHom ℂ)*F.map (Rat.castHom ℂ))*ᵥv
    rw [rat_map_mul_rect]
  refine ⟨n,K,fun z => ?_⟩
  change (cplxRatBasis E*ᵥz∈U) ↔ _
  constructor
  · intro hz
    obtain ⟨v,hv⟩ := (hF _).mp hz
    exact ⟨v,by rw [e,hv,lineq]⟩
  · rintro ⟨v,rfl⟩
    have h0 : cplxRatBasis F*ᵥv∈U := (hF _).mpr ⟨v,rfl⟩
    obtain ⟨w,hw⟩ := hRange _ h0
    rw [e,← hw,lineq,hw]
    exact h0

theorem rational_compression_anchor_coordinates (E : Matrix D J ℚ)
    (he : Function.Injective (fun z : J→ℚ => E*ᵥz))
    (a : D→ℂ) (ha : ∀ d, CoeffRat (a d)) (hRange : ∃ z, cplxRatBasis E*ᵥz=a) :
    ∃ z : J→ℚ, cplxRatBasis E*ᵥ(fun j => (z j:ℂ))=a := by
  choose r hr using ha
  obtain ⟨z,hz⟩ := rational_linear_solution_of_complex E r (by simpa only [hr] using hRange)
  refine ⟨z,?_⟩
  ext d
  have e := congrArg (fun q : ℚ => (q:ℂ)) (congrFun hz d)
  simpa [Matrix.mulVec,dotProduct,cplxRatBasis,hr] using e

#print axioms rational_compression_coordinate_space
#print axioms rational_compression_anchor_coordinates
end
end LeanSuite.PPTSlot
