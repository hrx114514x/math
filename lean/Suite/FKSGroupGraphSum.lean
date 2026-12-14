import Suite.FKSGroupGraph
import Suite.FKSCriticalFinish

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

def listedMatchingComponents (edges : E → Finset V) (s t : Finset E) :
    Finset (MatchingLinkComponent edges s t) :=
  open Classical in Finset.univ.image (linkComponentMk edges s t)

def actualComponentVertices (edges : E → Finset V) (s t : Finset E)
    (C : MatchingLinkComponent edges s t) : Finset ((↥s) ⊕ (↥t)) :=
  open Classical in Finset.univ.filter (fun v => linkComponentMk edges s t v = C)

def taggedMatchingLinks (edges : E → Finset V) (s t : Finset E) : Finset ((↥s) × (↥t)) :=
  open Classical in Finset.univ.filter (fun p => matchingLinkAdj edges s t (.inl p.1) (.inr p.2))

def actualComponentLinks (edges : E → Finset V) (s t : Finset E)
    (C : MatchingLinkComponent edges s t) : Finset ((↥s) × (↥t)) :=
  open Classical in (taggedMatchingLinks edges s t).filter
    (fun p => linkComponentMk edges s t (.inl p.1) = C)

theorem actualComponentLinks_endpoints (edges : E → Finset V) (s t : Finset E)
    (C : MatchingLinkComponent edges s t) (p : (↥s) × (↥t))
    (hp : p ∈ actualComponentLinks edges s t C) :
    Sum.inl p.1 ∈ actualComponentVertices edges s t C ∧
      Sum.inr p.2 ∈ actualComponentVertices edges s t C := by
  classical
  obtain ⟨hp,hl⟩ := Finset.mem_filter.mp hp
  have hAdj : matchingLinkAdj edges s t (.inl p.1) (.inr p.2) := (Finset.mem_filter.mp hp).2
  have hr : linkComponentMk edges s t (.inr p.2) = C := (Quot.sound hAdj).symm.trans hl
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩⟩

theorem actualComponent_vertex_sum (edges : E → Finset V) (s t : Finset E) :
    (∑ C ∈ listedMatchingComponents edges s t, (actualComponentVertices edges s t C).card) =
      s.card+t.card := by
  classical
  rw [listedMatchingComponents]
  unfold actualComponentVertices
  rw [← Finset.card_eq_sum_card_image (linkComponentMk edges s t) Finset.univ]
  simp

theorem actualComponent_link_sum (edges : E → Finset V) (s t : Finset E) :
    (∑ C ∈ listedMatchingComponents edges s t, (actualComponentLinks edges s t C).card) =
      (taggedMatchingLinks edges s t).card := by
  classical
  symm
  unfold actualComponentLinks
  apply Finset.card_eq_sum_card_fiberwise (f := fun p : (↥s) × (↥t) => linkComponentMk edges s t (.inl p.1))
  intro p _
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem taggedMatchingLinks_card (edges : E → Finset V) (s t : Finset E) :
    (taggedMatchingLinks edges s t).card = (componentLinks edges s t).card := by
  classical
  let m : ((↥s) × (↥t)) → E × E := fun p => (p.1.1,p.2.1)
  have hi : Function.Injective m := by
    intro p q H
    exact Prod.ext (Subtype.ext (congrArg Prod.fst H)) (Subtype.ext (congrArg Prod.snd H))
  rw [← Finset.card_image_of_injective _ hi]
  congr 1
  ext p
  constructor
  · intro hp
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨e.1.2,e.2.2⟩,(Finset.mem_filter.mp he).2⟩
  · intro hp
    obtain ⟨hpt,H⟩ := Finset.mem_filter.mp hp
    obtain ⟨hps,hpt⟩ := Finset.mem_product.mp hpt
    exact Finset.mem_image.mpr
      ⟨(⟨p.1,hps⟩,⟨p.2,hpt⟩),Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩,rfl⟩

/-- The tagged component's edges correspond exactly to the original
left/right meeting pairs restricted to its two finite sides. -/
theorem actualComponentLinks_card (edges : E → Finset V) (s t : Finset E)
    (C : MatchingLinkComponent edges s t) :
    (actualComponentLinks edges s t C).card =
      (componentLinks edges (leftMatchingComponent edges s t C)
        (rightMatchingComponent edges s t C)).card := by
  classical
  let m : ((↥s) × (↥t)) → E × E := fun p => (p.1.1,p.2.1)
  have hi : Function.Injective m := by
    intro p q H
    exact Prod.ext (Subtype.ext (congrArg Prod.fst H)) (Subtype.ext (congrArg Prod.snd H))
  rw [← Finset.card_image_of_injective _ hi]
  congr 1
  ext p
  constructor
  · intro hp
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hleft,hright⟩ := actualComponentLinks_endpoints edges s t C e he
    have HL := (Finset.mem_filter.mp hleft).2
    have HR := (Finset.mem_filter.mp hright).2
    have HE : matchingLinkAdj edges s t (.inl e.1) (.inr e.2) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(mem_leftMatchingComponent edges s t C _).mpr ⟨e.1.2,HL⟩,
       (mem_rightMatchingComponent edges s t C _).mpr ⟨e.2.2,HR⟩⟩,HE⟩
  · intro hp
    obtain ⟨hside,H⟩ := Finset.mem_filter.mp hp
    obtain ⟨hL,hR⟩ := Finset.mem_product.mp hside
    obtain ⟨hs,hsC⟩ := (mem_leftMatchingComponent edges s t C p.1).mp hL
    obtain ⟨ht,htC⟩ := (mem_rightMatchingComponent edges s t C p.2).mp hR
    exact Finset.mem_image.mpr ⟨(⟨p.1,hs⟩,⟨p.2,ht⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩,hsC⟩,rfl⟩

theorem componentLinks_card_real (edges : E → Finset V) (s t : Finset E) :
    ((componentLinks edges s t).card:ℝ) = ∑ e ∈ s, ∑ f ∈ t, touchReal edges e f := by
  classical
  rw [componentLinks,← Finset.sum_boole]
  have HS : (∑ x ∈ s.product t, if (edges x.1 ∩ edges x.2).Nonempty then (1:ℝ) else 0) =
      ∑ e ∈ s, ∑ f ∈ t, if (edges e ∩ edges f).Nonempty then (1:ℝ) else 0 :=
    Finset.sum_product s t (fun x : E × E => if (edges x.1 ∩ edges x.2).Nonempty then (1:ℝ) else 0)
  rw [HS]
  apply Finset.sum_congr rfl
  intro e he
  apply Finset.sum_congr rfl
  intro f hf
  unfold touchReal
  by_cases H : Disjoint (edges e) (edges f)
  · have hN : ¬ (edges e ∩ edges f).Nonempty := by
      intro J
      exact (Finset.not_disjoint_iff_nonempty_inter.mpr J) H
    simp [H,hN]
  · simp [H,Finset.not_disjoint_iff_nonempty_inter.mp H]

/-- The pointwise sum of component link budgets is exactly the expression
whose independent expectation was computed in FKS.expected_pair_link_budget. -/
theorem actual_netLinkBudget_sum (edges : E → Finset V) (s t : Finset E) :
    (∑ C ∈ listedMatchingComponents edges s t,
      (2*((actualComponentLinks edges s t C).card:ℝ) - ((actualComponentVertices edges s t C).card:ℝ))) =
      netLinkBudget edges s t := by
  have H := actualComponent_vertex_sum edges s t
  have J := actualComponent_link_sum edges s t
  have H' := congrArg (fun n : ℕ => (n:ℝ)) H
  have J' := congrArg (fun n : ℕ => (n:ℝ)) J
  push_cast at H' J'
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,H',J',taggedMatchingLinks_card,componentLinks_card_real,netLinkBudget]

/-- A bound on each component, with the actual cardinalities, closes the
conditional cost comparison for the whole pair. The missing inequality
is local to the component, not the stochastic aggregation. -/
theorem conditional_component_cost_sum
    (edges : E → Finset V) (s t : Finset E)
    (cost : MatchingLinkComponent edges s t → ℝ)
    (H : ∀ C ∈ listedMatchingComponents edges s t,
      cost C ≤
        2*((actualComponentLinks edges s t C).card:ℝ) - (actualComponentVertices edges s t C).card) :
    (∑ C ∈ listedMatchingComponents edges s t, cost C) ≤ netLinkBudget edges s t := by
  rw [← actual_netLinkBudget_sum]
  exact Finset.sum_le_sum H

#print axioms conditional_component_cost_sum
#print axioms actualComponentLinks_endpoints
#print axioms actualComponent_link_sum
#print axioms actualComponentLinks_card
#print axioms actual_netLinkBudget_sum
end
end FKS
