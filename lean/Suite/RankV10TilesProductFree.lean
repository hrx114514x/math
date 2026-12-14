import Suite.PPTTiles
import Suite.RankV10LiteralMatrixEdgeBoundBase
namespace PPTRank
open scoped Matrix BigOperators Classical ComplexOrder
namespace TilesEdge
open PPTTiles
/-- The literal Tiles projector has no product in its range,
rather than only being nonseparable. -/
theorem seed_literal_product_free
    (a b : I→ℂ) (hn : tens a b≠0) :
    tens a b∉LinearMap.range seedC.mulVecLin := by
  classical
  rintro ⟨x,hx⟩
  have symm : seedC.transpose=seedC := by
    ext i j
    exact congrArg cq (congrArg (fun M : Matrix Basis Basis ℚ => M i j) seed_symmetric)
  have h (k : K) : dotProduct (tileC k) (tens a b)=0 := by
    rw [←hx]
    change (tileC k) ⬝ᵥ (seedC *ᵥ x)=0
    rw [Matrix.dotProduct_mulVec,←symm,Matrix.vecMul_transpose,seedC_kills,zero_dotProduct]
  rcases tiles_unextendible a b h with H|H
  · exact hn (funext fun i => by simp [tens,H])
  · exact hn (funext fun i => by simp [tens,H])
#print axioms seed_literal_product_free
end TilesEdge
end PPTRank

