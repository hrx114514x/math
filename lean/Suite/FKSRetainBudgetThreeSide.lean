import Suite.FKSRetainBudgetSmallSides

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {P : Type} [DecidableEq P]

def rankPenalty (i : ℕ) : ℝ := 1/3-starSurcharge (i:ℝ)

theorem small_three_per_unit (p t q : ℕ) (hp : p ≤ 2)
    (ht : 5 ≤ t) (hT : t ≤ if p = 2 then 7 else 12)
    (hQ : q ≤ if p = 0 then 0 else p+1) :
    coverlistR t q ≤ ((t:ℝ)-1)/(if p = 0 then 100 else if p = 1 then 90 else 80) := by
  interval_cases p
  · have h0 : q = 0 := by simpa using hQ
    simpa [h0] using coverlist_three_small_rate₀ t ht (by simpa using hT)
  · simpa using coverlist_three_small_rate₁ t q ht (by simpa using hT) (by simpa using hQ)
  · simpa using coverlist_three_small_rate₂ t q ht (by simpa using hT) (by simpa using hQ)

/-- Coverlist (iii), nonexceptional all-low triples (zero or one rank-two
edge, or ranks (2,2,4)). The small table comes from the real bound
R(t,q); no independently computed score is used in the proof. -/
theorem coverlist_three_low_typical (ps : Finset P) (t q : P → ℕ) (cost : P → ℝ)
    (i j k : ℕ) (hr : 2 ≤ i ∧ i ≤ j ∧ j ≤ k ∧ k ≤ 4)
    (htyp : 3 ≤ j ∨ k = 4)
    (p : ℕ) (hpc : p = (if i = 2 then 1 else 0) + (if j = 2 then 1 else 0))
    (hmin : ∀ u ∈ ps, 4 ≤ t u)
    (hmax : ∀ u ∈ ps, t u ≤ if p = 2 then 7 else 12)
    (hq : ∀ u ∈ ps, q u ≤ if p = 0 then 0 else p+1)
    (hcap : (∑ u ∈ ps, (t u-1 : ℕ)) ≤ (i:ℝ)+j+k)
    (h₄ : ∀ u ∈ ps, t u = 4 → cost u ≤ 1/160)
    (h₅ : ∀ u ∈ ps, 5 ≤ t u → cost u ≤ coverlistR (t u) (q u)) :
    (∑ u ∈ ps, cost u) ≤ 1/5 ∧
      (∑ u ∈ ps, cost u) + 1/400 ≤ rankPenalty i + rankPenalty j + rankPenalty k := by
  let r : ℝ := if p = 0 then 100 else if p = 1 then 90 else 80
  have hp : p ≤ 2 := by
    by_cases A : i = 2 <;> by_cases B : j = 2 <;> simp [A,B] at hpc <;> omega
  have hpos : 0 < r := by unfold r; interval_cases p <;> norm_num
  have per (u : P) (hu : u ∈ ps) : cost u ≤ ((t u:ℝ)-1)/r := by
    by_cases H : t u = 4
    · rw [H]
      apply (h₄ u hu H).trans
      unfold r
      interval_cases p <;> norm_num
    · have H5 : 5 ≤ t u := by have HH := hmin u hu; omega
      exact (h₅ u hu H5).trans (small_three_per_unit p _ _ hp H5 (hmax u hu) (hq u hu))
  have H := aggregate_cover_rate ps t cost r ((i:ℝ)+j+k) hpos
      (fun u hu => (by decide : 1 ≤ 4).trans (hmin u hu)) hcap per
  have hin : 2 ≤ i ∧ i ≤ 4 := ⟨hr.1,by omega⟩
  have hjn : 2 ≤ j ∧ j ≤ 4 := ⟨by omega,by omega⟩
  have hkn : 3 ≤ k ∧ k ≤ 4 := ⟨by omega,hr.2.2.2⟩
  have bound : (((i:ℝ)+j+k)/r ≤ 1/5) ∧
       (((i:ℝ)+j+k)/r + 1/400 ≤ rankPenalty i + rankPenalty j + rankPenalty k) := by
    have i0 := hin.1
    have i1 := hin.2
    have j0 := hjn.1
    have j1 := hjn.2
    have k0 := hkn.1
    have k1 := hkn.2
    interval_cases i <;> interval_cases j <;> interval_cases k <;>
      try omega
    all_goals
      norm_num at hpc
      subst p
      norm_num [r,rankPenalty,starSurcharge]
  exact ⟨H.trans bound.1,(add_le_add_right H _).trans bound.2⟩

theorem rank_penalty_gap (i : ℕ) (hi : 2 ≤ i) :
    -1/21 ≤ rankPenalty i - componentSideFee i := by
  by_cases h : i ≤ 4
  · interval_cases i <;> norm_num [rankPenalty,componentSideFee,starSurcharge]
  · have h5 : (5:ℝ) ≤ (i:ℝ) := by exact_mod_cast (show 5 ≤ i by omega)
    have HH := star_surcharge_anti (by norm_num : (2:ℝ) ≤ 5) h5
    have HH' : starSurcharge (i:ℝ) ≤ 4/21 := HH.trans (by norm_num [starSurcharge])
    simp only [rankPenalty,componentSideFee,if_neg h,sub_zero]
    linarith only [HH']

theorem rank_penalty_high (i : ℕ) (hi : 5 ≤ i) :
    1/7 ≤ rankPenalty i ∧ componentSideFee i = 0 := by
  have h5 : (5:ℝ) ≤ (i:ℝ) := by exact_mod_cast hi
  have H := star_surcharge_anti (by norm_num : (2:ℝ) ≤ 5) h5
  have H' : starSurcharge (i:ℝ) ≤ 4/21 := H.trans (by norm_num [starSurcharge])
  exact ⟨by unfold rankPenalty; linarith only [H'],if_neg (by omega)⟩

theorem side_fee_le (i : ℕ) : componentSideFee i ≤ 4/42 := by
  unfold componentSideFee
  split
  · rename_i H
    have HH : (i:ℝ) ≤ 4 := by exact_mod_cast H
    linarith only [HH]
  · norm_num

/-- Coverlist (iii) if any covering rank is at least five. The sum
above charges only low-rank vertices even if other ranks are unbounded. -/
theorem coverlist_three_with_high (i j k : ℕ) (R : ℝ) (hi : 2 ≤ i) (hj : 2 ≤ j)
    (hk : 5 ≤ k) (hr : R ≤ componentSideFee i + componentSideFee j + componentSideFee k) :
    R ≤ 1/5 ∧ R + 1/400 ≤ rankPenalty i+rankPenalty j+rankPenalty k := by
  have hk' := rank_penalty_high k hk
  have hi' := rank_penalty_gap i hi
  have hj' := rank_penalty_gap j hj
  have hf₁ := side_fee_le i
  have hf₂ := side_fee_le j
  constructor <;> linarith only [hk'.1,hk'.2,hi',hj',hf₁,hf₂,hr]

#print axioms coverlist_three_low_typical
#print axioms coverlist_three_with_high
end
end FKS
