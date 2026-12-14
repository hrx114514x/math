import Suite.RankV10TensorRectangleDirectSumFree
import Suite.PPTTiles
import Mathlib.LinearAlgebra.Trace
namespace PPTRank
open scoped Matrix BigOperators Classical ComplexOrder
/-- The trace of a literal finite idempotent matrix is its actual
range rank, using the complementary range and kernel decomposition. -/
theorem literal_matrix_idempotent_trace_finrank
    {I : Type*} [Fintype I] [DecidableEq I] (P : Matrix I I ℂ) (hP : P*P=P) :
    P.trace=(Module.finrank ℂ (LinearMap.range P.mulVecLin):ℂ) := by
  let F := P.mulVecLin
  have hid : F.comp F=F := by rw [←Matrix.mulVecLin_mul,hP]
  have hproj : LinearMap.IsProj (LinearMap.range F) F := by
    refine ⟨LinearMap.mem_range_self F,?_⟩
    rintro _ ⟨z,rfl⟩
    exact DFunLike.congr_fun hid z
  have h := hproj.trace
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ I)] at h
  have K : LinearMap.toMatrix (Pi.basisFun ℂ I) (Pi.basisFun ℂ I) F=P := by
    ext i j
    rw [LinearMap.toMatrix_apply,Pi.basisFun_repr,Pi.basisFun_apply]
    change P.mulVec (Pi.single j 1) i=P i j
    simp [Matrix.mulVec_single_one]
  rwa [K] at h
namespace TilesEdge
open PPTTiles
theorem tiles_actual_rank_four : Module.finrank ℂ (LinearMap.range seedC.mulVecLin)=4 := by
  have h := literal_matrix_idempotent_trace_finrank seedC seedC_idempotent
  rw [seedC_trace] at h
  exact_mod_cast h.symm
#print axioms literal_matrix_idempotent_trace_finrank
#print axioms tiles_actual_rank_four
end TilesEdge
end PPTRank

