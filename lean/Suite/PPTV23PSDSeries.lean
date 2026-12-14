import Suite.PPTV23ClockSuperMatrix
import Suite.PPTV23PSDUniformEntries
import Mathlib.Topology.Instances.Matrix

namespace LeanSuite.PPTSlot
open scoped Matrix BigOperators Matrix.L2OpNorm ComplexOrder Topology
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]
local notation "M" => Matrix A A ℂ

theorem isClosed_literal_psd : IsClosed {X : M | X.PosSemidef} := by
  have eq : {X : M | X.PosSemidef} =
      {X : M | Xᴴ=X} ∩ ⋂ v : A→ℂ,{X : M | 0≤LeanSuite.GlueV10.form X v v} := by
    ext X
    simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter,Matrix.PosSemidef,Matrix.IsHermitian,
      LeanSuite.GlueV10.form]
  rw [eq]
  apply IsClosed.inter (isClosed_eq continuous_id.matrix_conjTranspose continuous_id)
  apply isClosed_iInter
  intro v
  apply isClosed_le continuous_const
  unfold LeanSuite.GlueV10.form Matrix.mulVec dotProduct
  fun_prop

theorem psd_finite_sum_actual {I : Type} (S : Finset I) (X : I→M)
    (p : ∀ i∈S,(X i).PosSemidef) : (∑ i∈S,X i).PosSemidef := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Matrix.PosSemidef.zero : (0:M).PosSemidef)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (p a (Finset.mem_insert_self _ _)).add (ih (fun i hi => p i (Finset.mem_insert_of_mem hi)))

theorem psd_hasSum_actual {I : Type} (X : I→M) (T : M) (h : HasSum X T)
    (p : ∀ i,(X i).PosSemidef) : T.PosSemidef :=
  isClosed_literal_psd.mem_of_tendsto h (Filter.Eventually.of_forall (fun S => psd_finite_sum_actual S X (fun i _ => p i)))

theorem poissonMap_cp {K : Type} [Fintype K] [DecidableEq K]
    (G : Matrix K K ℂ→ₗ[ℂ]Matrix K K ℂ) (g : (PPTChoi.choi G).PosSemidef) (t : ℝ) (ht : 0≤t) :
    (PPTChoi.choi (poissonMap G t)).PosSemidef :=
  psd_hasSum_actual _ _ (poissonMap_choi_HasSum G t) (fun j =>
    LeanSuite.GlueV10.real_smul_psd _ (poissonWeight_nonneg _ ht j) (mapPower0_choi_psd G g j))

#print axioms isClosed_literal_psd
#print axioms poissonMap_cp
end
end LeanSuite.PPTSlot
