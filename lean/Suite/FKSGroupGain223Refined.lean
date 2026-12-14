import Suite.FKSRetainBudgetSmallSides

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable {P : Type} [DecidableEq P]

theorem gain_coverlist_223_costs_refined (ps : Finset P) (t q : P → ℕ) (cost : P → ℝ)
    (ht : ∀ p ∈ ps, 4 ≤ t p ∧ t p ≤ 6) (hq : ∀ p ∈ ps, q p ≤ 3)
    (hcap : (∑ p ∈ ps, (t p-1 : ℕ)) ≤ (7:ℝ))
    (h₄ : ∀ p ∈ ps, t p = 4 → cost p ≤ 1/160)
    (h₅ : ∀ p ∈ ps, 5 ≤ t p → cost p ≤ coverlistR (t p) (q p)) :
    (∑ p ∈ ps, cost p) ≤ (6337:ℝ)/127008 ∧
    ((∀ p ∈ ps, t p ≠ 6) → (∑ p ∈ ps, cost p) ≤ (1:ℝ)/21-1/100) := by
  have hsmall (H : ∀ p ∈ ps, t p ≠ 6) : (∑ p ∈ ps, cost p) ≤ 7/225 := by
    apply aggregate_cover_rate ps t cost 225 7 (by norm_num)
      (fun p hp => (by decide : 1 ≤ 4).trans (ht p hp).1) hcap
    intro p hp
    obtain ⟨hlo,hhi⟩ := ht p hp
    have hnot := H p hp
    by_cases H₄ : t p = 4
    · rw [H₄]
      exact (h₄ p hp H₄).trans (by norm_num)
    · have H₅ : t p = 5 := by omega
      have hb := h₅ p hp (by omega)
      rw [H₅] at hb ⊢
      exact hb.trans (by norm_num; exact coverlist_223_five_rate _ (hq p hp))
  refine ⟨?_, fun h => (hsmall h).trans (by norm_num)⟩
  by_cases H : ∃ p ∈ ps, t p = 6
  · obtain ⟨p,hp,H₆⟩ := H
    have hunique : ∀ r ∈ ps, r = p := by
      intro r hr
      by_contra hne
      have sub : ({p,r} : Finset P) ⊆ ps := by
        intro a ha
        rcases (by simpa using ha : a = p ∨ a = r) with rfl | rfl
        · exact hp
        · exact hr
      have v := Finset.sum_le_sum_of_subset_of_nonneg sub
        (fun i _ _ => Nat.zero_le (t i - 1))
      have hcapN : (∑ p ∈ ps, (t p-1 : ℕ)) ≤ 7 := by exact_mod_cast hcap
      have hp' : p ≠ r := Ne.symm hne
      simp [hp',H₆] at v
      have Ht := (ht r hr).1
      omega
    have hs : ps = {p} := Finset.Subset.antisymm
      (fun r hr => Finset.mem_singleton.mpr (hunique r hr))
      (Finset.singleton_subset_iff.mpr hp)
    have hb := h₅ p hp (by omega)
    have hqp := hq p hp
    rw [H₆] at hb
    rw [hs,Finset.sum_singleton]
    exact hb.trans (coverlist_223_six _ hqp)
  · have HH (p : P) (hp : p ∈ ps) : t p ≠ 6 := fun h => H ⟨p,hp,h⟩
    exact (hsmall HH).trans (by norm_num)

#print axioms gain_coverlist_223_costs_refined
end
end FKS
