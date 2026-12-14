import Suite.FKSGroupCapacityBasicSingleton
import Suite.FKSGroupCapacityRestrictPrice
import Suite.FKSGroupCapacityBasicNoSingleton

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem capacity_forced_outside_feasible (ed : E→Finset V) (b : V→ℕ)
    (P : E→Prop) [DecidablePred P] (x : E→ℝ) (hx : CapacityFeasible ed b x)
    (hbin : ∀ e,¬P e→x e=0 ∨ x e=1) :
    CapacityMatching ed b (capacityForcedOutside P x) := by
  classical
  let y (e : {e // P e}) := x e.1
  have HE : capacityExtendVec P x y=x := by funext e; simp [capacityExtendVec,y]
  intro v
  have H := capacity_restriction_load_eq ed P x y hbin v
  rw [HE] at H
  have H0 : 0≤∑ e∈incidentEdges (fun e : {e // P e} => ed e.1) v,y e :=
    Finset.sum_nonneg (fun e _ => (hx.1 e.1).1)
  have HB : (projectedDegree ed (capacityForcedOutside P x) v:ℝ)≤(b v:ℝ) := by
    calc
      _ ≤ (∑ e∈incidentEdges (fun e : {e // P e} => ed e.1) v,y e)+
          (projectedDegree ed (capacityForcedOutside P x) v:ℝ) := le_add_of_nonneg_left H0
      _ = (∑ e∈incidentEdges ed v,x e) := H.symm
      _ ≤ _ := hx.2 v
  exact_mod_cast HB

/-- In a basic integer-capacity equality point, a vertex touched by
a positive nonsingleton has exactly one unit left after removing its
value-one singleton labels. This uses the actual clone proof. -/
theorem capacity_basic_unit_after_singletons (ed : E→Finset V) (b : V→ℕ)
    (x w : E→ℝ) (hne : ∀ e,(ed e).Nonempty) (hw : ∀ e,0<w e)
    (H : x∈(capacitySet ed b).extremePoints ℝ)
    (hs : SupportsCapacityPrice ed b w (fun e => discount (ed e).card*x e)) :
    ∀ e v,0<x e→2≤(ed e).card→v∈ed e→
      b v-projectedDegree ed
        (capacityForcedOutside (fun f => 0<x f ∧ 2≤(ed f).card) x) v=1 := by
  classical
  have hx : CapacityFeasible ed b x := H.1
  let P (e : E) := 0<x e ∧ 2≤(ed e).card
  have hbi (e : E) (he : ¬P e) : x e=0 ∨ x e=1 := by
    by_cases hpos : 0<x e
    · have hsmall : ¬2≤(ed e).card := fun h => he ⟨hpos,h⟩
      have hCard : (ed e).card=1 := by have := (hne e).card_pos; omega
      obtain ⟨v,hEV⟩ := Finset.card_eq_one.mp hCard
      exact capacity_basic_support_singleton_integral ed b x w hne H hs e v hEV (hw e)
    · exact Or.inl (le_antisymm (le_of_not_gt hpos) (hx.1 e).1)
  have h1 (e : E) (he : e∈capacityForcedOutside P x) : (ed e).card=1 := by
    obtain ⟨_,hP,hX⟩ := Finset.mem_filter.mp he
    have hsmall : ¬2≤(ed e).card := fun q => hP ⟨by rw [hX]; norm_num,q⟩
    have hpos := (hne e).card_pos
    omega
  have hf := capacity_forced_outside_feasible ed b P x hx hbi
  have hE := capacity_restricted_extreme ed b P x H hbi
  have hSP := capacity_restricted_supporting_price ed b P x w hbi h1 hf hs
  have hU := capacity_basic_positive_nonsingletons_require_unit
    (fun e : {e // P e} => ed e.1)
    (fun v => b v-projectedDegree ed (capacityForcedOutside P x) v)
    (fun e => x e.1) (fun e => w e.1) (fun e => e.2.2) (fun e => e.2.1)
    (fun e => hw e.1) hE hSP
  exact fun e v he hr hv => hU ⟨e,he,hr⟩ v hv

#print axioms capacity_basic_unit_after_singletons
end
end FKS
