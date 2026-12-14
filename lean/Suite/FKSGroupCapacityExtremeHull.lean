import Suite.FKSGroupCapacityExtreme

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem capacitySet_compact (ed : E→Finset V) (b : V→ℕ) : IsCompact (capacitySet ed b) := by
  let Q : Set (E→ℝ) := Set.pi Set.univ (fun _ => Set.Icc 0 1)
  let C : V→Set (E→ℝ) := fun v => {x | (∑ e∈incidentEdges ed v,x e)≤(b v:ℝ)}
  have H : capacitySet ed b = Q ∩ ⋂ v,C v := by
    ext x
    simp [capacitySet,Q,C,Set.mem_pi,Pi.le_def,forall_and]
  rw [H]
  exact (isCompact_univ_pi (fun _ => isCompact_Icc)).inter_right
    (isClosed_iInter fun v =>
      isClosed_le (continuous_finset_sum _ (fun e _ => continuous_apply e)) continuous_const)

theorem capacitySet_convex (ed : E→Finset V) (b : V→ℕ) : Convex ℝ (capacitySet ed b) := by
  intro x hx y hy a d ha hd had
  change (∀ e,0≤x e ∧ x e≤1) ∧ ∀ v,(∑ e∈incidentEdges ed v,x e)≤(b v:ℝ) at hx
  change (∀ e,0≤y e ∧ y e≤1) ∧ ∀ v,(∑ e∈incidentEdges ed v,y e)≤(b v:ℝ) at hy
  refine ⟨fun e => ?_,fun v => ?_⟩
  · change 0≤a*x e+d*y e ∧ a*x e+d*y e≤1
    refine ⟨add_nonneg (mul_nonneg ha (hx.1 e).1) (mul_nonneg hd (hy.1 e).1),?_⟩
    have h₁ := mul_le_mul_of_nonneg_left (hx.1 e).2 ha
    have h₂ := mul_le_mul_of_nonneg_left (hy.1 e).2 hd
    linarith only [h₁,h₂,had]
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    have h₁ := mul_le_mul_of_nonneg_left (hx.2 v) ha
    have h₂ := mul_le_mul_of_nonneg_left (hy.2 v) hd
    nlinarith only [h₁,h₂,had]

/-- The actual compact fractional capacity region is recovered from its
basic feasible points; this suffices for coordinate support arguments
on exposed optimum faces as well. -/
theorem capacitySet_from_basic (ed : E→Finset V) (b : V→ℕ)
    {T : Set (E→ℝ)} (hc : IsClosed T) (hv : Convex ℝ T)
    (h : (capacitySet ed b).extremePoints ℝ ⊆ T) :
    capacitySet ed b ⊆ T := by
  have H := closure_minimal (convexHull_min h hv) hc
  rwa [closure_convexHull_extremePoints (capacitySet_compact ed b) (capacitySet_convex ed b)] at H

#print axioms capacitySet_from_basic
end
end FKS
