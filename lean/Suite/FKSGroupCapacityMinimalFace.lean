import Suite.FKSGroupCapacityRelativeSegment
import Suite.FKSEqualityMinimalFace

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem capacity_lawHull_support_price_bound (ed : E → Finset V) (b : V→ℕ) (x w : E → ℝ)
    (hw : SupportsCapacityPrice ed b w (edgeMass ed x)) (p : E → ℝ) (hp : p∈CapacityLawHull ed b) :
    objective w p ≤ objective w (edgeMass ed x) := by
  obtain ⟨r,hr,hm⟩ := hp
  rw [← show marginal r=p from funext hm]
  exact capacity_law_price_upper_bound ed b w _ r hr hw

theorem capacity_allSupportingEqualities_extreme (ed : E → Finset V) (b : V→ℕ) (x : E → ℝ) :
    IsExtreme ℝ (CapacityLawHull ed b) (capacityAllSupportingEqualities ed b x) := by
  classical
  refine ⟨fun _ h => h.1,?_⟩
  rintro p hp q hq z hz ⟨a,c,ha,hb,hab,hs⟩
  refine ⟨⟨hp,?_⟩,⟨hq,?_⟩⟩
  all_goals
    intro w hw
    let M := objective w (edgeMass ed x)
    have Hp : objective w p≤M := capacity_lawHull_support_price_bound ed b x w hw p hp
    have Hq : objective w q≤M := capacity_lawHull_support_price_bound ed b x w hw q hq
    have H := congrArg (objective w) hs
    rw [objective_add_eq,objective_smul,objective_smul,hz.2 w hw] at H
    change a*objective w p+c*objective w q=M at H
    have hB : a*M+c*M=M := by rw [← add_mul,hab,one_mul]
    first
    | change objective w p=M
      apply le_antisymm Hp
      by_contra! hd
      have hh := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hd ha)
        (mul_le_mul_of_nonneg_left Hq hb.le)
      rw [H,hB] at hh
      exact (lt_irrefl _) hh
    | change objective w q=M
      apply le_antisymm Hq
      by_contra! hd
      have hh := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left Hp ha.le)
        (mul_lt_mul_of_pos_left hd hb)
      rw [H,hB] at hh
      exact (lt_irrefl _) hh

/-- Actual smallest face on the positive integer-capacity residual.
The affine equations are the saturated singleton totals and the
unit-capacity plane totals, with parallel labels kept distinct. -/
theorem capacity_prescribedFace_minimal_residual (ed : E→Finset V) (b : V→ℕ) (x : E→ℝ)
    (hne : ∀ e,(ed e).Nonempty) (hx : CapacityFeasible ed b x)
    (hPos : ∀ e,0<x e) (hstrict : ∀ e,(ed e).card=1→x e<1) :
    IsExtreme ℝ (CapacityLawHull ed b) (capacityPrescribedFace ed b x) ∧
    edgeMass ed x∈capacityPrescribedFace ed b x ∧
    ∀ F : Set (E→ℝ),IsExtreme ℝ (CapacityLawHull ed b) F→edgeMass ed x∈F→
      capacityPrescribedFace ed b x⊆F := by
  refine ⟨?_,⟨general_integer_capacity_FKS ed b x hne hx,fun _ _ => rfl⟩,?_⟩
  · rw [capacity_prescribed_eq_all_supports ed b x hne hx hPos hstrict]
    exact capacity_allSupportingEqualities_extreme ed b x
  · intro F hF hy p hp
    obtain ⟨q,hq,hseg⟩ := capacity_prescribed_reverse_open_segment ed b x hne hx hPos hstrict p hp
    exact (hF.2 hp.1 hq hy hseg).1

#print axioms capacity_prescribedFace_minimal_residual
end
end FKS
