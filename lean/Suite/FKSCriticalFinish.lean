import Suite.FKSCriticalNeighborhood
import Suite.FKSExpectation

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def touchReal (ed : E → Finset V) (e f : E) : ℝ :=
  if Disjoint (ed e) (ed f) then 0 else 1

def netLinkBudget (ed : E → Finset V) (s t : Finset E) : ℝ :=
  2*(∑ e ∈ s, ∑ f ∈ t, touchReal ed e f) - ((s.card : ℝ) + (t.card : ℝ))

/-- Section 6's exact link-minus-vertices expectation under independent
draws from the actual matching law; no component estimate is assumed. -/
theorem expected_pair_link_budget (ed : E → Finset V) (p : Finset E → ℝ)
    (h : ∑ m, p m = 1) :
    (∑ s : Finset E, ∑ t : Finset E, p s*p t*netLinkBudget ed s t) =
      2*closedSurplus ed (marginal p) := by
  classical
  let L (s t : Finset E) := ∑ e ∈ s, ∑ f ∈ t, touchReal ed e f
  let z := marginal p
  have hsplit :
      (∑ s : Finset E, ∑ t : Finset E, p s*p t*netLinkBudget ed s t) =
      2*(∑ s : Finset E, ∑ t : Finset E, p s*p t*L s t) -
      (∑ s : Finset E, ∑ t : Finset E, p s*p t*(s.card:ℝ)) -
      (∑ s : Finset E, ∑ t : Finset E, p s*p t*(t.card:ℝ)) := by
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    dsimp [netLinkBudget,L]
    ring
  rw [hsplit]
  have hs (s : Finset E) : (∑ t : Finset E, p s*p t*(s.card:ℝ)) = p s*(s.card:ℝ) := by
    calc
      _ = (p s * (s.card:ℝ)) * ∑ t, p t := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ = _ := by rw [h,mul_one]
  have ht (s : Finset E) : (∑ t : Finset E, p s*p t*(t.card:ℝ)) =
      p s*(∑ t : Finset E, p t*(t.card:ℝ)) := by simp [Finset.mul_sum,mul_assoc]
  simp_rw [hs,ht]
  rw [← Finset.sum_mul,h,one_mul,expected_card]
  have hl : (∑ s : Finset E, ∑ t : Finset E, p s*p t*L s t) =
      ∑ e, z e * (∑ f ∈ closedNeighbors ed e, z f) := by
    rw [show (∑ s : Finset E, ∑ t : Finset E, p s*p t*L s t) =
      ∑ e, ∑ f, z e*z f*touchReal ed e f from expected_independent_links p p _]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.mul_sum,closedNeighbors,blockers,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f _
    by_cases hef : Disjoint (ed e) (ed f) <;> simp [touchReal,hef]
  rw [hl]
  simp only [closedSurplus,mul_sub, mul_one,Finset.sum_sub_distrib,z]
  ring

/-- It suffices to prove the later manuscript comparison on the critical
distributions produced by section two. That comparison remains a hypothesis. -/
def LaterFKSComparison (V : Type) [DecidableEq V] [Fintype V] : Prop :=
  ∀ (F : Type) [DecidableEq F] [Fintype F] (ed : F → Finset V),
    (∀ e, (ed e).Nonempty) →
    ∀ d : CriticalDistribution ed,
      2*d.t*closedSurplus ed (discountMap ed d.x) ≤
        ∑ s : Finset F, ∑ t : Finset F, d.law s*d.law t*netLinkBudget ed s t

theorem fullFKS_of_later_comparison (h : LaterFKSComparison V) : GeneralFKS V E := by
  classical
  intro ed he x hx
  by_contra hbad
  have hfail : ∃ x ∈ fracSet ed, discountMap ed x ∉ LawHull ed := ⟨x,hx,hbad⟩
  obtain ⟨F,d,f,sub,hsub,⟨p⟩⟩ := section_two_of_failure ed he hfail
  letI := d
  letI := f
  have hw := h F sub hsub p
  rw [expected_pair_link_budget sub p.law p.law_valid.2.1,
    show marginal p.law = p.t • (discountMap sub p.x) from funext p.marginals_exact] at hw
  exact critical_contradiction _ _ _ p.t_pos p.t_lt_one p.surplus_positive hw p.surplus_scaled_strict

theorem critical_support_no_parallel (ed : E → Finset V) (d : CriticalDistribution ed) :
    Function.Injective ed := by
  intro e f hef
  apply (feasible_all_columns_independent ed d.x d.extreme d.fractional_pos).injective
  funext v
  simp [incidence,hef]

#print axioms critical_support_no_parallel
#print axioms expected_pair_link_budget
#print axioms fullFKS_of_later_comparison
end
end FKS
