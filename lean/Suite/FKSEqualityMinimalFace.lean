import Suite.FKSEqualityRelativeSegment

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 750000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem objective_add_eq (w a b : E → ℝ) : objective w (a+b) = objective w a+objective w b := by
  simp only [objective,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem lawHull_support_price_bound (ed : E → Finset V) (x w : E → ℝ)
    (hw : SupportsDiscount ed x w) (p : E → ℝ) (hp : p∈LawHull ed) :
    objective w p ≤ objective w (edgeMass ed x) := by
  obtain ⟨r,hr,hm⟩ := hp
  rw [← show marginal r=p from funext hm]
  exact law_score_upper_bound ed w _ r hr hw

theorem allSupportingEqualities_extreme (ed : E → Finset V) (x : E → ℝ) :
    IsExtreme ℝ (LawHull ed) (allSupportingEqualities ed x) := by
  classical
  refine ⟨fun _ h => h.1,?_⟩
  rintro p hp q hq z hz ⟨a,b,ha,hb,hab,hs⟩
  refine ⟨⟨hp,?_⟩,⟨hq,?_⟩⟩
  all_goals
    intro w hw
    let M := objective w (edgeMass ed x)
    have Hp : objective w p≤M := lawHull_support_price_bound ed x w hw p hp
    have Hq : objective w q≤M := lawHull_support_price_bound ed x w hw q hq
    have H := congrArg (objective w) hs
    rw [objective_add_eq,objective_smul,objective_smul,hz.2 w hw] at H
    change a*objective w p+b*objective w q=M at H
    have hB : a*M+b*M=M := by rw [← add_mul,hab,one_mul]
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

theorem discount_mem_prescribedFace (ed : E → Finset V) (x : E → ℝ)
    (he : ∀ e, (ed e).Nonempty) (hx : Feasible ed x) :
    edgeMass ed x∈prescribedFace ed x := by
  refine ⟨general_nonuniform_FKS ed he x hx,fun S hS => ?_⟩
  exact saturated_group_mass ed x (fun _ => 0) S hS

/-- Genuine smallest face of the matching polytope, not merely the
    intersection of the known equations: every extreme subset of the
    full polytope containing the discount point contains this one. -/
theorem prescribedFace_minimal_positive (ed : E → Finset V) (x : E → ℝ)
    (he : ∀ e, (ed e).Nonempty) (hx : Feasible ed x) (hxp : ∀ e, 0 < x e) :
    IsExtreme ℝ (LawHull ed) (prescribedFace ed x) ∧
    edgeMass ed x∈prescribedFace ed x ∧
    ∀ F : Set (E → ℝ), IsExtreme ℝ (LawHull ed) F → edgeMass ed x∈F →
      prescribedFace ed x⊆F := by
  refine ⟨?_,discount_mem_prescribedFace ed x he hx,?_⟩
  · rw [prescribedFace_eq_allSupportingEqualities ed x he hx hxp]
    exact allSupportingEqualities_extreme ed x
  · intro F hF hy p hp
    obtain ⟨q,hq,hseg⟩ := prescribedFace_reverse_open_segment ed x he hx hxp p hp
    exact (hF.2 hp.1 hq hy hseg).1

#print axioms allSupportingEqualities_extreme
#print axioms prescribedFace_minimal_positive
end
end FKS
