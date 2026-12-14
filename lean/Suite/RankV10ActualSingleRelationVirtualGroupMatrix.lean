import Suite.RankV10ActualSingleRelationGroupCompletion
import Mathlib.LinearAlgebra.Matrix.ToLin
namespace PPTRank
open scoped Matrix BigOperators
set_option maxHeartbeats 2000000

/-- Genuine finite matrix for a virtual group reconstructed from the
same projected actual map and a legitimate compensated section. -/
noncomputable def actualOneRelationVirtualGroupMatrix
    {ι : Type*} [Fintype ι] [DecidableEq ι] (I G : Finset ι) (k : ι) (hk : k∈I)
    (D : actualPureOneRelationSpace I→ₗ[ℂ](ι→ℂ)) :
    Matrix {i // i∈G} {i // i∈G} ℂ :=
  LinearMap.toMatrix' ((LinearMap.pi (fun i : {i // i∈G} => (LinearMap.proj i.1).comp D)).comp
    (actualOneRelationGroupSection I G k hk))

theorem actual_one_relation_virtual_group_matrix_is_adjoint
    {ι A : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup A] [Module ℂ A]
    (I G : Finset ι) (k : ι) (hk : k∈I) (hG : k∉G)
    (cov : ι→A→ₗ[ℂ] ℂ)
    (D Dp : actualPureOneRelationSpace I→ₗ[ℂ](ι→ℂ))
    (mixed : ∀ x y : actualPureOneRelationSpace I,
      (∑ i,(star ((x:ι→ℂ) i)*Dp y i) • cov i)=
      ∑ i,(star (D x i)*(y:ι→ℂ) i) • cov i)
    (a : A) (aG : ∀ j∈G,cov j a=1) (ak : cov k a=0) :
    actualOneRelationVirtualGroupMatrix I G k hk Dp =
      (actualOneRelationVirtualGroupMatrix I G k hk D)ᴴ := by
  classical
  ext i j
  simp only [actualOneRelationVirtualGroupMatrix,Matrix.conjTranspose_apply,LinearMap.toMatrix'_apply,
    LinearMap.comp_apply,LinearMap.pi_apply,LinearMap.proj_apply]
  have H := actual_one_relation_induced_group_adjoint_pairing I G k hk hG cov D Dp mixed a aG ak
    (oneRelationUnitVector i : {x // x∈G}→ℂ) (oneRelationUnitVector j : {x // x∈G}→ℂ)
  have eq (z : {x // x∈G}) : (fun j' : {x // x∈G} => if j'=z then (1:ℂ) else 0)=oneRelationUnitVector z := by
    funext i
    simp [oneRelationUnitVector,Pi.single_apply,eq_comm]
  simp_rw [eq]
  simpa [oneRelationUnitVector,Pi.single_apply,eq_comm] using H

#print axioms actual_one_relation_virtual_group_matrix_is_adjoint
end PPTRank
