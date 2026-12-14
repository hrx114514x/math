import Suite.FKSGroupCapacityStrictReserve

namespace FKS
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- Exact nonuniform rank discounts for finite labelled integer-capacity
hypergraphs, including singleton edges and parallel labels. -/
theorem general_integer_capacity_FKS (ed : E→Finset V) (cap : V→ℕ) (x : E→ℝ)
    (hne : ∀ e,(ed e).Nonempty) (hx : CapacityFeasible ed cap x) :
    ∃ Ω : Finset E→ℝ, CapacityLaw ed cap Ω ∧
      ∀ e,marginal Ω e=discount (ed e).card*x e := by
  apply capacity_FKS_with_singleton_reserve ed cap x x hne hx hx.1 (fun _ _ => rfl)
  intro v
  let L := ∑ e ∈ incidentEdges (fun e : BigEdge ed => ed e.1) v,x e.1
  have HL : 0≤L := Finset.sum_nonneg (fun e _ => (hx.1 e.1).1)
  have Hu : (⌊L⌋₊:ℝ)≤L := Nat.floor_le HL
  have hS : L+(∑ e : OneEdge ed v,x e.1)≤(cap v:ℝ) :=
    (capacity_load_split ed x hne v).le.trans (hx.2 v)
  change (∑ e : OneEdge ed v,x e.1)≤(cap v:ℝ)-((⌊L⌋₊:ℝ)+2*(L-(⌊L⌋₊:ℝ))/3)
  have Hdiff : 0≤L-(⌊L⌋₊:ℝ) := sub_nonneg.mpr Hu
  have Hcut : 2*(L-(⌊L⌋₊:ℝ))/3≤L-(⌊L⌋₊:ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<3)).mpr
    linarith only [Hdiff]
  linarith only [Hcut,hS]

#print axioms general_integer_capacity_FKS
end
end FKS
