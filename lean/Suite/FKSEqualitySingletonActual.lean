import Suite.FKSRetainBudgetCenter
import Suite.FKSCriticalNeighborhood

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

theorem discount_rank_le_one {i : ℕ} (hi : 1 ≤ i) : discount i ≤ 1 := by
  have h := star_discount_le (by decide : 1 ≤ 1) hi
  simpa [discount,rankFactor] using h

theorem discount_rank_lt_one {i : ℕ} (hi : 2 ≤ i) : discount i < 1 := by
  have h := star_discount_le (by decide : 1 ≤ 2) hi
  exact h.trans_lt (by norm_num [discount,rankFactor])

/-- The only positive support that can touch a point of discounted load
one is its singleton edges. There is no integrality or extremality
hypothesis, and parallel singleton labels are allowed. -/
theorem singleton_saturation_from_load_one (ed : E → Finset V) (x : E → ℝ)
    (he : ∀ e, (ed e).Nonempty) (hx : Feasible ed x) (v : V)
    (hy : (∑ e ∈ Finset.univ.filter (fun e => v ∈ ed e), edgeMass ed x e) = 1) :
    ((∑ e ∈ Finset.univ.filter (fun e => v ∈ ed e), x e) = 1) ∧
      ∀ e, 0 < x e → v ∈ ed e → ed e = {v} := by
  let U := Finset.univ.filter (fun e => v ∈ ed e)
  have hle (e : E) : edgeMass ed x e ≤ x e := by
    simpa [edgeMass] using mul_le_mul_of_nonneg_right
      (discount_rank_le_one (Finset.card_pos.mpr (he e))) (hx.1 e)
  have H : (∑ e ∈ U, edgeMass ed x e) ≤ ∑ e ∈ U,x e :=
    Finset.sum_le_sum (fun e _ => hle e)
  rw [show (∑ e ∈ U, edgeMass ed x e) = 1 from hy] at H
  have HC : (∑ e ∈ U,x e) = 1 := le_antisymm (hx.2 v) H
  refine ⟨HC,fun e hp hm => ?_⟩
  by_contra! Hbad
  have hcard : 2 ≤ (ed e).card := by
    have hn := Finset.card_pos.mpr (he e)
    by_contra! h₂
    have H₁ : (ed e).card = 1 := by omega
    have HH : ({v} : Finset V) ⊆ ed e := Finset.singleton_subset_iff.mpr hm
    exact Hbad (Finset.eq_of_subset_of_card_le HH (by simp [H₁])).symm
  have hlt : edgeMass ed x e < x e := by
    simpa [edgeMass] using mul_lt_mul_of_pos_right (discount_rank_lt_one hcard) hp
  have H' := Finset.sum_lt_sum (s:=U) (fun f _ => hle f)
    ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩,hlt⟩
  rw [HC,show (∑ e ∈ U, edgeMass ed x e) = 1 from hy] at H'
  exact lt_irrefl _ H'

#print axioms singleton_saturation_from_load_one
end
end FKS
