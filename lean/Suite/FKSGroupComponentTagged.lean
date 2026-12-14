import Suite.FKSGroupComponentOrdinary
import Suite.FKSRetainBudgetSixAccounting

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
variable {edges : E → Finset V} {h : E → ℝ} {s t a b : Finset E}

def componentLabels (a b : Finset E) : Finset (E ⊕ E) :=
  (a.map ⟨Sum.inl,Sum.inl_injective⟩) ∪ (b.map ⟨Sum.inr,Sum.inr_injective⟩)

theorem mem_componentLabels_left (a b : Finset E) (e : E) :
    Sum.inl e ∈ componentLabels a b ↔ e ∈ a := by
  simp [componentLabels]

theorem mem_componentLabels_right (a b : Finset E) (e : E) :
    Sum.inr e ∈ componentLabels a b ↔ e ∈ b := by
  simp [componentLabels]

theorem componentLabels_disjoint (a b : Finset E) :
    Disjoint (a.map (⟨Sum.inl,Sum.inl_injective⟩ : E ↪ (E⊕E)))
      (b.map (⟨Sum.inr,Sum.inr_injective⟩ : E ↪ (E⊕E))) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  rcases v with e | e <;> simp_all

theorem componentLabels_card (a b : Finset E) : (componentLabels a b).card = a.card+b.card := by
  simp [componentLabels,Finset.card_union_of_disjoint (componentLabels_disjoint a b)]

theorem componentLabels_sum {M : Type} [AddCommMonoid M] (a b : Finset E) (f : E ⊕ E → M) :
    (∑ v ∈ componentLabels a b,f v) = (∑ e ∈ a,f (.inl e))+(∑ e ∈ b,f (.inr e)) := by
  simp [componentLabels,Finset.sum_union (componentLabels_disjoint a b)]

/-- The exact uniform tie saving is at least the manuscript's
rank-dependent saving, even if the shortest tied edge is smaller
than the current edge. -/
theorem ordinary_mean_tied_rank_bound (A : BlockerAssignment edges h s) (e : E)
    (hrank : 2 ≤ (edges e).card) (htie : 2*loss edges s h e = h (A.pivot e)) :
    ordinaryChoiceMean A e ≤
      componentBase (edges e).card * ((edges e).card:ℝ)/((edges e).card+1:ℝ) := by
  let i := (edges e).card
  let r := (edges (A.shortestTie (A.pivot e))).card
  have H := (A.shortestTie_spec e (A.pivot e)
    ((A.mem_tieClients e (A.pivot e)).mpr ⟨rfl,htie⟩)).2
  have H' : (r:ℝ) ≤ i := by exact_mod_cast H
  have Hrat : (r:ℝ)/(r+1) ≤ (i:ℝ)/(i+1) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [H']
  have hc : 0 ≤ componentBase i := by linarith only [componentBase_ge i hrank]
  rw [ordinary_means_tied_exact A e htie,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left Hrat hc

/-- A nonrejected vertex of rank at most three saves at least 1/200
relative to its actual rank cost. -/
theorem ordinary_rank_three_weak_saving (A : BlockerAssignment edges h s) (e : E)
    (hrank : 2 ≤ (edges e).card) (hsmall : (edges e).card ≤ 3)
    (hweak : 2*loss edges s h e ≤ h (A.pivot e)) :
    1/200 ≤ componentBase (edges e).card - ordinaryChoiceMean A e := by
  rcases lt_or_eq_of_le hweak with H | H
  · rw [ordinary_means_strict A e H]
    linarith only [componentBase_ge (edges e).card hrank]
  · have hc := ordinary_mean_tied_rank_bound A e hrank H
    interval_cases hr : (edges e).card <;> norm_num [hr,componentBase,starSurcharge] at hc ⊢ <;> linarith only [hc]

theorem ordinary_side_weak_total_saving (A : BlockerAssignment edges h s) (side : Finset E)
    (hrank : ∀ e, 2 ≤ (edges e).card)
    (e : E) (he : e ∈ side) (hsmall : (edges e).card ≤ 3)
    (hweak : 2*loss edges s h e ≤ h (A.pivot e)) :
    1/200 ≤ (∑ g ∈ side, componentBase (edges g).card) - ∑ g ∈ side, ordinaryChoiceMean A g := by
  rw [← Finset.sum_sub_distrib]
  have H := ordinary_rank_three_weak_saving A e (hrank e) hsmall hweak
  exact H.trans <| Finset.single_le_sum
    (f := fun g => componentBase (edges g).card - ordinaryChoiceMean A g)
    (fun g _ => sub_nonneg.mpr (ordinary_means_le_full A g (hrank g))) he

#print axioms componentLabels_sum
#print axioms ordinary_mean_tied_rank_bound
#print axioms ordinary_side_weak_total_saving
end
end FKS
