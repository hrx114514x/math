import Suite.FKSComponentCharges
import Suite.FKSStarQActual

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {P : Type} [DecidableEq P]

/-- The actual right-hand side R(t,q) of the manuscript's refined estimate. -/
def coverlistR (t q : ℕ) : ℝ :=
  max 0 (((t:ℝ)-4)/(3*t) - 2*(25/126)*((t:ℝ)-q)/(3*t) +
    ((25/126):ℝ)^2*q*((t:ℝ)-q)/(12*t))

/-- The two-cover cases need only a uniform charge per unit of the
pseudoforest budget (and hence no case split on how stars coexist). -/
theorem coverlist_two_small_rate₁ (t q : ℕ) (ht : 5 ≤ t) (hT : t ≤ 6) (hq : q ≤ 2) :
    coverlistR t q ≤ ((t:ℝ)-1)/144 := by
  interval_cases t <;> interval_cases q <;> norm_num [coverlistR]

theorem coverlist_two_small_rate₀ (t : ℕ) (ht : 5 ≤ t) (hT : t ≤ 8) :
    coverlistR t 0 ≤ ((t:ℝ)-1)/192 := by
  interval_cases t <;> norm_num [coverlistR]

theorem coverlist_three_small_rate₀ (t : ℕ) (ht : 5 ≤ t) (hT : t ≤ 12) :
    coverlistR t 0 ≤ ((t:ℝ)-1)/100 := by
  interval_cases t <;> norm_num [coverlistR]

theorem coverlist_three_small_rate₁ (t q : ℕ) (ht : 5 ≤ t) (hT : t ≤ 12) (hq : q ≤ 2) :
    coverlistR t q ≤ ((t:ℝ)-1)/90 := by
  interval_cases t <;> interval_cases q <;> norm_num [coverlistR]

theorem coverlist_three_small_rate₂ (t q : ℕ) (ht : 5 ≤ t) (hT : t ≤ 7) (hq : q ≤ 3) :
    coverlistR t q ≤ ((t:ℝ)-1)/80 := by
  interval_cases t <;> interval_cases q <;> norm_num [coverlistR]

theorem coverlist_223_five_rate (q : ℕ) (hq : q ≤ 3) :
    coverlistR 5 q ≤ (4:ℝ)/225 := by
  interval_cases q <;> norm_num [coverlistR]

theorem coverlist_223_six (q : ℕ) (hq : q ≤ 3) :
    coverlistR 6 q ≤ 6337/127008 := by
  interval_cases q <;> norm_num [coverlistR]

theorem aggregate_cover_rate (ps : Finset P) (t : P → ℕ) (cost : P → ℝ)
    (m cap : ℝ) (hm : 0 < m)
    (hmin : ∀ p ∈ ps, 1 ≤ t p)
    (hcap : (∑ p ∈ ps, (t p - 1 : ℕ)) ≤ cap)
    (h : ∀ p ∈ ps, cost p ≤ ((t p:ℝ)-1)/m) :
    (∑ p ∈ ps, cost p) ≤ cap/m := by
  have H := Finset.sum_le_sum h
  rw [← Finset.sum_div] at H
  have Heq : (∑ p ∈ ps, ((t p:ℝ)-1)) = ((∑ p ∈ ps, (t p-1 : ℕ)):ℝ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro p hp
    simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) (hmin p hp)).symm
  calc
    _ ≤ (∑ p ∈ ps, ((t p:ℝ)-1)) / m := H
    _ = ((∑ p ∈ ps, (t p - 1 : ℕ)):ℝ) / m := congrArg (fun z : ℝ => z / m) Heq
    _ ≤ cap / m := (div_le_div_iff_of_pos_right hm).mpr (by exact_mod_cast hcap)

/-- All positive charges in a coverlist with two small covering ranks;
q enumerates two-edge-covered leaves, not two-edges in the cover. -/
theorem coverlist_two_low_sum (ps : Finset P) (t q : P → ℕ) (cost : P → ℝ)
    (hasTwo : Bool)
    (hmin : ∀ p ∈ ps, 4 ≤ t p)
    (hmax : ∀ p ∈ ps, t p ≤ if hasTwo then 6 else 8)
    (hq : ∀ p ∈ ps, q p ≤ if hasTwo then 2 else 0)
    (hcap : (∑ p ∈ ps, (t p-1 : ℕ)) ≤ if hasTwo then (6:ℝ) else 8)
    (h₄ : ∀ p ∈ ps, t p = 4 → cost p ≤ 1/160)
    (h₅ : ∀ p ∈ ps, 5 ≤ t p → cost p ≤ coverlistR (t p) (q p)) :
    (∑ p ∈ ps, cost p) ≤ 1/24 := by
  cases hasTwo with
  | false =>
    apply (aggregate_cover_rate ps t cost 192 8 (by norm_num)
      (fun p hp => (by decide : 1 ≤ 4).trans (hmin p hp)) (by simpa using hcap) ?_).trans
    · norm_num
    intro p hp
    by_cases H : t p = 4
    · rw [H]
      exact (h₄ p hp H).trans (by norm_num)
    · have h5 : 5 ≤ t p := by have H' := hmin p hp; omega
      have q0 : q p = 0 := Nat.eq_zero_of_le_zero (by simpa using hq p hp)
      exact (h₅ p hp h5).trans (by
        rw [q0]; exact coverlist_two_small_rate₀ _ h5 (by simpa using hmax p hp))
  | true =>
    apply (aggregate_cover_rate ps t cost 144 6 (by norm_num)
      (fun p hp => (by decide : 1 ≤ 4).trans (hmin p hp)) (by simpa using hcap) ?_).trans
    · norm_num
    intro p hp
    by_cases H : t p = 4
    · rw [H]
      exact (h₄ p hp H).trans (by norm_num)
    · have h5 : 5 ≤ t p := by have H' := hmin p hp; omega
      exact (h₅ p hp h5).trans (coverlist_two_small_rate₁ _ _ h5
        (by simpa using hmax p hp) (by simpa using hq p hp))

/-- Aggregate the dangerous (2,2,3) profile directly. If any positive
six-leaf charge occurs, its five units prohibit even one additional
positive charge. Without such a charge the per-unit bound is stronger. -/
theorem coverlist_223_costs (ps : Finset P) (t q : P → ℕ) (cost : P → ℝ)
    (ht : ∀ p ∈ ps, 4 ≤ t p ∧ t p ≤ 6) (hq : ∀ p ∈ ps, q p ≤ 3)
    (hcap : (∑ p ∈ ps, (t p-1 : ℕ)) ≤ (7:ℝ))
    (h₄ : ∀ p ∈ ps, t p = 4 → cost p ≤ 1/160)
    (h₅ : ∀ p ∈ ps, 5 ≤ t p → cost p ≤ coverlistR (t p) (q p)) :
    (∑ p ∈ ps, cost p) ≤ (1:ℝ)/21+1/400 ∧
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
    exact (hb.trans (coverlist_223_six _ hqp)).trans (by norm_num)
  · have HH (p : P) (hp : p ∈ ps) : t p ≠ 6 := fun h => H ⟨p,hp,h⟩
    exact (hsmall HH).trans (by norm_num)

#print axioms coverlist_two_low_sum
#print axioms coverlist_223_costs
end
end FKS
