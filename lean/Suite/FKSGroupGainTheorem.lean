import Suite.FKSGroupGainAllCases
import Suite.FKSGroupFinitePlanePrimeWitness

namespace FKS
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- The manuscript's cubic rank-only improvement at arbitrary integral
capacities, jointly with the ordinary target on every edge. -/
theorem gain_cubic_no_plane (ed : E→Finset V) (b : V→ℕ) (x : E→ℝ)
    (hne : ∀ e,(ed e).Nonempty) (hx : CapacityFeasible ed b x) :
    ∃ p : Finset E→ℝ, CapacityLaw ed b p ∧
      (∀ e,edgeMass ed x e≤marginal p e) ∧
      (∀ e,2≤(ed e).card → ¬HasPositiveLiteralPlane ed x e →
        (1+(1/10^28)/((ed e).card:ℝ)^3)*edgeMass ed x e≤marginal p e) := by
  classical
  obtain ⟨p,hp,hM⟩ := gain_integer_capacity_all_cases ed b x hne hx
  refine ⟨p,hp,?_,?_⟩
  · intro e
    rw [hM,noPlaneGainCoefficient,edgeMass]
    apply mul_le_mul_of_nonneg_right _ (hx.1 e).1
    split
    · have H : (0:ℝ)≤(1/10^28)/((ed e).card:ℝ)^3 := by positivity
      exact le_mul_of_one_le_right (sampling_discount_nonneg (hne e).card_pos) (by linarith only [H])
    · simp
  · intro e he hN
    rw [hM,noPlaneGainCoefficient,if_pos ⟨he,hN⟩,edgeMass]
    ring_nf
    exact le_rfl

/-- A universal positive cubic gain exists, and no strictly smaller
real exponent works uniformly even at unit capacities. -/
theorem gain_cubic_is_optimal :
    UnitNoPlaneGain (1/10^28) ∧
    ∀ c s : ℝ,0<c→s<3 →
      ∃ (V E : Type) (_ : DecidableEq V) (_ : Fintype V) (_ : DecidableEq E) (_ : Fintype E)
        (ed : E→Finset V) (x : E→ℝ),
        Feasible ed x ∧ (∀ e,2≤(ed e).card ∧ 0<x e ∧ ¬HasPositiveLiteralPlane ed x e) ∧
        (∀ e f,e≠f→¬Disjoint (ed e) (ed f)) ∧
        ¬∃ p : Finset E→ℝ,Law ed p ∧
          ∀ e,(1+c/((ed e).card:ℝ)^s)*(discount (ed e).card*x e)≤marginal p e :=
  ⟨gain_unit_capacity_all_cases,no_universal_no_plane_gain_below_cubic⟩

#print axioms gain_cubic_no_plane
#print axioms gain_cubic_is_optimal
end
end FKS
