import Suite.FKSPartitionOrdinary
import Suite.FKSComponentCharges

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {edges : E → Finset V} {h : E → ℝ} {s : Finset E}

theorem ordinary_means_le_full (a : BlockerAssignment edges h s) (e : E)
    (hrank : 2 ≤ (edges e).card) :
    ordinaryChoiceMean a e ≤ 1/3+starSurcharge ((edges e).card:ℝ) := by
  have hi : (2:ℝ) ≤ (edges e).card := by exact_mod_cast hrank
  have hp := star_surcharge_nonneg (t := ((edges e).card:ℝ)) (by linarith only [hi])
  rcases lt_trichotomy (2*loss edges s h e) (h (a.pivot e)) with H | H | H
  · rw [ordinary_means_strict a e H]
    linarith only [hp]
  · rw [ordinary_means_tied_exact a e H]
    apply mul_le_of_le_one_right (by linarith only [hp])
    apply (div_le_iff₀ (by positivity)).mpr
    simp
  · rw [ordinary_means_rejected a e H]

theorem ordinary_means_le_two_thirds (a : BlockerAssignment edges h s) (e : E)
    (hrank : 2 ≤ (edges e).card) :
    ordinaryChoiceMean a e ≤ 2/3 := by
  have hi : (2:ℝ) ≤ (edges e).card := by exact_mod_cast hrank
  have H := star_surcharge_anti (show (2:ℝ) ≤ 2 by norm_num) hi
  have H' := ordinary_means_le_full a e hrank
  rw [show starSurcharge 2 = 1/3 by norm_num [starSurcharge]] at H
  linarith only [H,H']

/-- The exact two-client loss identity from Section 8. Both actual
blocker sets are counted once except for the unique common neighbor.
Their union is the opposite side of the component. -/
theorem two_vertex_side_loss_sum (edges : E → Finset V) (h : E → ℝ)
    (s side : Finset E) (e f g : E)
    (hu : blockers edges s e ∪ blockers edges s f = side)
    (hi : blockers edges s e ∩ blockers edges s f = {g})
    (hw : (∑ j ∈ side, h j) = h e + h f) :
    loss edges s h e + loss edges s h f = h g := by
  have H := Finset.sum_union_inter (s₁ := blockers edges s e) (s₂ := blockers edges s f) (f := h)
  rw [hu,hi,Finset.sum_singleton,hw] at H
  unfold loss
  linarith only [H]

/-- Two vertices on one side with a unique common neighbor together cost
at most 13/14. The scalar hypotheses below are identity of their blocker
union with the opposite side and actual equal component weights. -/
theorem actual_two_vertex_ordinary (a : BlockerAssignment edges h s)
    (side : Finset E) (e f g : E)
    (hu : blockers edges s e ∪ blockers edges s f = side)
    (hi : blockers edges s e ∩ blockers edges s f = {g})
    (hw : (∑ j ∈ side, h j) = h e + h f)
    (he : 2 ≤ (edges e).card) (hf : 2 ≤ (edges f).card) :
    ordinaryChoiceMean a e + ordinaryChoiceMean a f ≤ 13/14 := by
  have hg : g ∈ blockers edges s e ∩ blockers edges s f := by simp [hi]
  have H := two_vertex_side_loss_sum edges h s side e f g hu hi hw
  have he' := a.highest e g (Finset.mem_inter.mp hg).1
  have hf' := a.highest f g (Finset.mem_inter.mp hg).2
  apply component_two_vertex_ordinary (loss edges s h f) (loss edges s h e)
    (h (a.pivot e)) (h (a.pivot f))
  · linarith only [H,he']
  · linarith only [H,hf']
  · exact ordinary_means_le_two_thirds a e he
  · exact ordinary_means_le_two_thirds a f hf
  · intro K
    rw [ordinary_means_strict a e K]
  · intro K
    rw [ordinary_means_strict a f K]
  · intro K
    rcases lt_or_eq_of_le K with J | J
    · rw [ordinary_means_strict a e J]; norm_num
    · exact ordinary_means_tied_cap a e he J
  · intro K
    rcases lt_or_eq_of_le K with J | J
    · rw [ordinary_means_strict a f J]; norm_num
    · exact ordinary_means_tied_cap a f hf J

/-- In the order-six two-sided case, a pair with neither edge strict
must be tied on both ends; neither can be rejected. -/
theorem actual_two_vertex_both_tied (a : BlockerAssignment edges h s)
    (side : Finset E) (e f g : E)
    (hu : blockers edges s e ∪ blockers edges s f = side)
    (hi : blockers edges s e ∩ blockers edges s f = {g})
    (hw : (∑ j ∈ side, h j) = h e + h f)
    (he : h (a.pivot e) ≤ 2 * loss edges s h e)
    (hf : h (a.pivot f) ≤ 2 * loss edges s h f) :
    2 * loss edges s h e = h (a.pivot e) ∧ 2 * loss edges s h f = h (a.pivot f) := by
  have hg : g ∈ blockers edges s e ∩ blockers edges s f := by simp [hi]
  have H := two_vertex_side_loss_sum edges h s side e f g hu hi hw
  have hge := a.highest e g (Finset.mem_inter.mp hg).1
  have hgf := a.highest f g (Finset.mem_inter.mp hg).2
  constructor <;> linarith only [H,hge,hgf,he,hf]

/-- In a star component, equal side weight forces the center to be
strict, regardless of the number of neighbors. -/
theorem star_component_center_strict (a : BlockerAssignment edges h s)
    (center : E) (hh : ∀ e, 0 < h e)
    (hw : (∑ j ∈ blockers edges s center, h j) = h center) :
    ordinaryChoiceMean a center = 0 := by
  apply ordinary_means_strict a center
  unfold loss
  rw [hw, sub_self, mul_zero]
  exact hh _

#print axioms actual_two_vertex_ordinary
#print axioms actual_two_vertex_both_tied
#print axioms star_component_center_strict
end
end FKS
