import Suite.RankV10TensorRectangleDirectSumRank
import Suite.RankV10TensorRectangleDirectSumPPT
import Suite.RankV10TilesProductFree
namespace PPTRank
open scoped Matrix BigOperators Classical ComplexOrder
open PPTTiles
namespace TilesEdge
set_option maxHeartbeats 5300000

/-- Concrete marginal matrices, retaining the original local indices. -/
def firstMarginal {A B R : Type*} [Fintype B] [AddCommMonoid R]
    (X : Matrix (A×B) (A×B) R) : Matrix A A R := fun p q => ∑ b,X (p,b) (q,b)

def secondMarginal {A B R : Type*} [Fintype A] [AddCommMonoid R]
    (X : Matrix (A×B) (A×B) R) : Matrix B B R := fun p q => ∑ a,X (a,p) (a,q)

/-- The rational Tiles marginals are nondegenerate, so the
actual first and second local supports are both three. -/
theorem tiles_actual_marginals_injective :
    Function.Injective (firstMarginal seedC).mulVecLin ∧ Function.Injective (secondMarginal seedC).mulVecLin := by
  have hf : (firstMarginal seed).det≠0 := by native_decide
  have hs : (secondMarginal seed).det≠0 := by native_decide
  have first : firstMarginal seedC=(firstMarginal seed).map cq := by
    ext i j
    change (∑ b,cq (seed (i,b) (j,b)))=cq (∑ b,seed (i,b) (j,b))
    rw [map_sum]
  have second : secondMarginal seedC=(secondMarginal seed).map cq := by
    ext i j
    change (∑ b,cq (seed (b,i) (b,j)))=cq (∑ b,seed (b,i) (b,j))
    rw [map_sum]
  constructor
  · change Function.Injective (fun w => (firstMarginal seedC)*ᵥw)
    apply Matrix.mulVec_injective_iff_isUnit.mpr
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    rw [first]
    change (cq.mapMatrix (firstMarginal seed)).det≠0
    rw [←RingHom.map_det]
    exact (map_ne_zero cq).mpr hf
  · change Function.Injective (fun w => (secondMarginal seedC)*ᵥw)
    apply Matrix.mulVec_injective_iff_isUnit.mpr
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    rw [second]
    change (cq.mapMatrix (secondMarginal seed)).det≠0
    rw [←RingHom.map_det]
    exact (map_ne_zero cq).mpr hs
#print axioms tiles_actual_marginals_injective
end TilesEdge
end PPTRank

