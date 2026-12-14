import Suite.PPTV15TilesCover
import Suite.PPTV15OrdinaryLocal

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Kronecker ComplexOrder
open PPTTiles
noncomputable section

def tilesSideScale (b : Bool) (k : K) : ℂ :=
  ((tilesSideCol b k)ᵀ*(tilesSideCol b k))⁻¹ () ()

theorem tilesSideP_entry (b : Bool) (k : K) (i j : I) :
    tilesSideP b k i j = tilesSideScale b k * (side b k i:ℂ)*(side b k j:ℂ) := by
  unfold tilesSideP cplxRat rationalGramProj tilesSideScale
  simp only [Matrix.map_apply,Matrix.mul_apply,Fintype.sum_unique,Matrix.transpose_apply,tilesSideCol]
  simp only [map_mul]
  change (side b k i:ℂ)*tilesSideScale b k*(side b k j:ℂ)=tilesSideScale b k*(side b k i:ℂ)*(side b k j:ℂ)
  ring

theorem tiles_pair_projection (k : K) :
    tilesSideP true k ⊗ₖ tilesSideP false k =
      (tilesSideScale true k*tilesSideScale false k)•pairOuter (tileC k) (tileC k) := by
  ext i j
  simp only [Matrix.kroneckerMap_apply,Matrix.kronecker_apply,tilesSideP_entry,Matrix.smul_apply,smul_eq_mul,
    pairOuter,tileC,tile,side,if_true,if_false,cq,Rat.cast_mul,map_mul]
  have h (x : ℚ) : star (x:ℂ)=(x:ℂ) := by simp
  simp [star_mul',h]
  ring

/-- The normalized Tiles seed has zero expectation on each actual
old paired line projector; thus it satisfies every desired seed
error exponent, not just the normalized marginal. -/
theorem normalizedTiles_pair_trace_zero (k : K) :
    (((tilesSideP true k) ⊗ₖ tilesSideP false k)*normalizedTilesC).trace=0 := by
  rw [tiles_pair_projection,smul_mul_assoc,Matrix.trace_smul,rankOne_trace_form]
  simp [LeanSuite.GlueV10.form,normalizedTiles_kills]

#print axioms normalizedTiles_pair_trace_zero
end
end LeanSuite.PPTSlot
