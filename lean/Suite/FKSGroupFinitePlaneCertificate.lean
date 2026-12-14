import Suite.FKSGroupFinitePlaneIntersection

namespace FKS
namespace FinitePlaneChart
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem every_point_used : usedVertices (line (K:=K))=Finset.univ := by
  classical
  ext p
  simp only [Finset.mem_univ,iff_true]
  rcases p with ⟨a,b⟩|u
  · exact Finset.mem_biUnion.mpr ⟨.inr (some a),Finset.mem_univ _,(mem_line _ _).mpr rfl⟩
  · exact Finset.mem_biUnion.mpr ⟨.inr none,Finset.mem_univ _,(mem_line _ _).mpr (by cases u <;> trivial)⟩

theorem datum_count : Fintype.card (Datum K)=(Fintype.card K+1)*Fintype.card K+1 := by
  simp only [Datum,Fintype.card_sum,Fintype.card_prod,Fintype.card_option]
  ring

/-- Explicit finite-field projective-plane certificate, from one
affine chart and the complete family of points at infinity. -/
def supportedPlane (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    SupportedPlane (line (K:=K)) (fun _ => 1/((Fintype.card K+1:ℕ):ℝ)) := by
  classical
  let k := Fintype.card K+1
  have hK : 0<Fintype.card K := Fintype.card_pos_iff.mpr ⟨0⟩
  have hN : (k:ℝ)≠0 := by exact_mod_cast (show k≠0 by dsimp [k]; omega)
  refine ⟨k,by dsimp [k]; omega,rank,fun _ => rfl,?_,?_,line_intersection_card,?_,?_⟩
  · rw [datum_count]
    dsimp [k]
  · rw [every_point_used,Finset.card_univ,datum_count]
    dsimp [k]
  · intro v _
    refine ⟨vertex_degree v,?_⟩
    unfold MatroidBounds.rankLoad
    rw [Finset.sum_const,nsmul_eq_mul,vertex_degree]
    change (k:ℝ)*(1/(k:ℝ))=1
    field_simp
  · intro v w _ _ H
    exact points_line_unique v w H

#print axioms supportedPlane
end
end FinitePlaneChart
end FKS
