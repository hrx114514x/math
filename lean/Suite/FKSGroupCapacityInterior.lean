import Suite.FKSGroupCapacityBasicReduction
import Suite.FKSGroupCapacityOptimalFace
import Suite.FKSGroupCapacityZeroPrice
import Suite.FKSGroupCapacityNonnegativePrice

namespace FKS
open scoped BigOperators
open Set
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

theorem capacity_positive_price_nonsingleton_support_needs_unit
    (ed : E→Finset V) (b : V→ℕ) (x w : E→ℝ)
    (hr : ∀ e,2≤(ed e).card) (hw : ∀ e,0<w e)
    (hx : CapacityFeasible ed b x)
    (hs : SupportsCapacityPrice ed b w (fun e => discount (ed e).card*x e)) :
    ∀ e v,0<x e→v∈ed e→b v=1 := by
  classical
  let M := ∑ e,w e*(discount (ed e).card*x e)
  have hne (e : E) : (ed e).Nonempty := Finset.card_pos.mp (by have := hr e; omega)
  have hA : x∈optimalCapacityFace ed b w M := by
    refine ⟨hx,?_⟩
    change adjustedCapacityPrice ed w x=M
    rw [adjustedCapacityPrice_eval]
  intro e v he hv
  obtain ⟨z,hZ,hM,hz⟩ := optimalCapacityFace_basic_with_edge ed b w M hne hs x hA e he
  have hsZ : SupportsCapacityPrice ed b w (fun e => discount (ed e).card*z e) := by
    rw [adjustedCapacityPrice_eval] at hM
    intro m hm
    rw [hM]
    exact hs m hm
  have H := capacity_basic_unit_after_singletons ed b z w hne hw hZ hsZ e v hz (hr e) hv
  have HE : capacityForcedOutside (fun f => 0<z f ∧ 2≤(ed f).card) z=∅ := by
    ext f
    simp only [capacityForcedOutside,Finset.mem_filter,Finset.mem_univ,true_and,Finset.not_mem_empty,iff_false]
    intro ⟨h₀,h₁⟩
    exact h₀ ⟨by rw [h₁]; norm_num,hr f⟩
  simpa [HE,projectedDegree] using H

/-- No nonzero supporting price exists at the discounted image of a
strictly positive nonsingleton instance with all capacities ≥2. -/
theorem capacity_nonsingleton_boundary_price_zero
    (ed : E→Finset V) (b : V→ℕ) (x w : E→ℝ)
    (hr : ∀ e,2≤(ed e).card) (hb : ∀ v,2≤b v)
    (hx : CapacityFeasible ed b x) (hPos : ∀ e,0<x e)
    (hs : SupportsCapacityPrice ed b w (fun e => discount (ed e).card*x e)) :
    ∀ e,w e=0 := by
  classical
  have hne (e : E) : (ed e).Nonempty := Finset.card_pos.mp (by have := hr e; omega)
  have hw (e : E) := capacity_support_price_nonnegative ed b x w hne hx hs e (hPos e)
  let P (e : E) := 0<w e
  have hz (e : E) (he : ¬P e) : w e=0 := le_antisymm (le_of_not_gt he) (hw e)
  have HS := capacity_support_restrict_zero_price ed b x w P hz hs
  have HF := capacityFeasible_restrict ed b P x hx
  have HM := capacity_positive_price_nonsingleton_support_needs_unit
    (fun e : {e // P e} => ed e.1) b (fun e => x e.1) (fun e => w e.1)
    (fun e => hr e.1) (fun e => e.2) HF HS
  intro e
  by_contra h
  have Hpos : P e := lt_of_le_of_ne (hw e) (Ne.symm h)
  obtain ⟨v,hv⟩ := hne e
  have HH := HM ⟨e,Hpos⟩ v (hPos e) hv
  have HB := hb v
  omega

#print axioms capacity_positive_price_nonsingleton_support_needs_unit
#print axioms capacity_nonsingleton_boundary_price_zero
end
end FKS
