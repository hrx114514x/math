import Suite.FKSGroupGainStrongAllBasic
import Suite.FKSGroupGainTheorem

namespace FKS
noncomputable section
set_option linter.unusedSectionVars false

/-- Index the three substantive conclusions of the rank-gain manuscript:
the simultaneous ordinary and cubic guarantees at unit and integer
capacities, the strict positive-basic strengthening, and sharpness. -/
theorem gain_rank_theorem_closed :
    UnitNoPlaneGain (1/10^28) ∧
    (∀ (V E : Type) [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
      (ed : E→Finset V) (b : V→ℕ) (x : E→ℝ),
      (∀ e,(ed e).Nonempty) → CapacityFeasible ed b x →
      ∃ p : Finset E→ℝ,CapacityLaw ed b p ∧ (∀ e,edgeMass ed x e≤marginal p e) ∧
        ∀ e,2≤(ed e).card → ¬HasPositiveLiteralPlane ed x e →
          (1+(1/10^28)/((ed e).card:ℝ)^3)*edgeMass ed x e≤marginal p e) ∧
    (∀ (V E : Type) [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
      (ed : E→Finset V) (x : E→ℝ), (∀ e,(ed e).Nonempty) →
      x∈(fracSet ed).extremePoints ℝ → (∀ e,0<x e) →
      ∃ p : Finset E→ℝ,Law ed p ∧ (∀ e,edgeMass ed x e≤marginal p e) ∧
        (∀ e,2≤(ed e).card → ¬HasPositiveLiteralPlane ed x e →
          (1+(1/10^28)/((ed e).card:ℝ)^3)*edgeMass ed x e≤marginal p e) ∧
        ∀ e,2≤(ed e).card → ¬GainSupportedSaturatedPlane ed x e → edgeMass ed x e<marginal p e) ∧
    (∀ c s : ℝ,0<c→s<3 →
      ∃ (V E : Type) (_ : DecidableEq V) (_ : Fintype V) (_ : DecidableEq E) (_ : Fintype E)
        (ed : E→Finset V) (x : E→ℝ),
        Feasible ed x ∧ (∀ e,2≤(ed e).card ∧ 0<x e ∧ ¬HasPositiveLiteralPlane ed x e) ∧
        (∀ e f,e≠f→¬Disjoint (ed e) (ed f)) ∧
        ¬∃ p : Finset E→ℝ,Law ed p ∧
          ∀ e,(1+c/((ed e).card:ℝ)^s)*edgeMass ed x e≤marginal p e) :=
  ⟨gain_unit_capacity_all_cases,
    fun _ _ _ _ _ _=>gain_cubic_no_plane,
    fun _ _ _ _ _ _=>gain_cubic_strict_all_positive_basic,
    no_universal_no_plane_gain_below_cubic⟩

#print axioms gain_rank_theorem_closed
end
end FKS
