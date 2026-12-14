import Suite.FKSRetainBudgetRankCounts
import Suite.FKSRetainBudgetThreeSide

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
variable {P : Type} [DecidableEq P]

/-- Few low-rank points implies at most four leaves in any positive-cost
star. With a total budget of four, this bound suffices for any pair
of coverers containing a high rank. -/
theorem coverlist_two_with_high (ps : Finset P) (t m : P → ℕ) (cost : P → ℝ)
    (hmin : ∀ p ∈ ps, 4 ≤ t p ∧ 4 ≤ m p)
    (hmax : ∀ p ∈ ps, m p ≤ 4)
    (hpos : ∀ p ∈ ps, 0 < cost p)
    (hcap : (∑ p ∈ ps, (m p-1 : ℕ)) ≤ (4:ℝ))
    (h₄ : ∀ p ∈ ps, t p = 4 → cost p ≤ 1/160)
    (h₅ : ∀ p ∈ ps, 5 ≤ t p → cost p ≤ clippedLeafResidual (m p)) :
    (∑ p ∈ ps, cost p) ≤ 1/24 := by
  have hlocal (p : P) (hp : p ∈ ps) : cost p ≤ ((m p:ℝ)-1)/480 := by
    have hm : m p = 4 := le_antisymm (hmax p hp) (hmin p hp).2
    have ht := (hmin p hp).1
    have ht4 : t p = 4 := by
      by_contra Hx
      have hi := h₅ p hp (by omega)
      rw [clippedLeafResidual_zero _ (hmax p hp)] at hi
      exact (not_lt_of_ge hi) (hpos p hp)
    rw [hm]
    exact (h₄ p hp ht4).trans (by norm_num)
  exact (aggregate_cover_rate ps m cost 480 4 (by norm_num)
      (fun p hp => (by decide : 1 ≤ 4).trans (hmin p hp).2) hcap hlocal).trans (by norm_num)


def lowPairUnits (i j : ℕ) : ℕ :=
  (if i ≤ 4 then i else 0)+(if j ≤ 4 then j else 0)

def pairTwoCount (i j : ℕ) : ℕ :=
  (if i = 2 then 1 else 0)+(if j = 2 then 1 else 0)

def pairOtherUnits (i j : ℕ) : ℕ :=
  (if i = 2 then 0 else i)+(if j = 2 then 0 else j)

/-- Complete two-cover profile from actual point capacity of cheap
coverers, the two-edge forest count, and the chosen local residual. -/
theorem coverlist_pair_profile (ps : Finset P) (t m q : P → ℕ) (cost : P → ℝ)
    (i j : ℕ) (hi : 2 ≤ i) (hj : 2 ≤ j)
    (hmin : ∀ p ∈ ps, 4 ≤ t p ∧ 4 ≤ m p)
    (hpos : ∀ p ∈ ps, 0 < cost p)
    (hcap : (∑ p ∈ ps, (m p-1 : ℕ)) ≤ lowPairUnits i j)
    (hcount : ∀ p ∈ ps, m p ≤ lowPairUnits i j ∧
      q p ≤ 2*pairTwoCount i j ∧ q p ≤ pairTwoCount i j+1 ∧
      t p ≤ q p + pairOtherUnits i j)
    (hlow : (i ≤ 4 ∧ j ≤ 4) → ∀ p ∈ ps, t p = m p)
    (h₄ : ∀ p ∈ ps, t p = 4 → cost p ≤ 1/160)
    (h₅ : ∀ p ∈ ps, 5 ≤ t p →
      cost p ≤ clippedLeafResidual (m p) ∧ cost p ≤ coverlistR (t p) (q p)) :
    (∑ p ∈ ps, cost p) ≤ 1/24 := by
  by_cases Hlo : i ≤ 4 ∧ j ≤ 4
  · have Hcap : (∑ p ∈ ps, (t p-1 : ℕ)) ≤ lowPairUnits i j := by
      calc
        _ = ∑ p ∈ ps, (m p-1 : ℕ) := Finset.sum_congr rfl (fun p hp => by rw [hlow Hlo p hp])
        _ ≤ _ := hcap
    by_cases Hi : i = 2 <;> by_cases Hj : j = 2
    · have hz : ∀ p, p ∉ ps := by
        intro p hp
        have Hq := (hcount p hp).2.2.1
        have Ht := (hcount p hp).2.2.2
        have Hm := (hmin p hp).1
        simp [pairTwoCount,pairOtherUnits,Hi,Hj] at Hq Ht
        omega
      have Hempty : ps = ∅ := by
        ext x
        simp [hz x]
      rw [Hempty,Finset.sum_empty]
      norm_num
    · have H6 : lowPairUnits i j ≤ 6 := by
        simp [lowPairUnits,Hlo.1,Hlo.2,Hi] <;> omega
      have hT (p : P) (hp : p ∈ ps) : t p ≤ 6 := by
        rw [hlow Hlo p hp]
        exact (hcount p hp).1.trans H6
      have hQ (p : P) (hp : p ∈ ps) : q p ≤ 2 := by
        simpa [pairTwoCount,Hi,Hj] using (hcount p hp).2.1
      exact coverlist_two_low_sum ps t q cost true
        (fun p hp => (hmin p hp).1) hT hQ (by simp; exact_mod_cast (Hcap.trans H6))
        h₄ (fun p hp H5 => (h₅ p hp H5).2)
    · have H6 : lowPairUnits i j ≤ 6 := by
        simp [lowPairUnits,Hlo.1,Hlo.2,Hj] <;> omega
      have hT (p : P) (hp : p ∈ ps) : t p ≤ 6 := by
        rw [hlow Hlo p hp]
        exact (hcount p hp).1.trans H6
      have hQ (p : P) (hp : p ∈ ps) : q p ≤ 2 := by
        simpa [pairTwoCount,Hi,Hj] using (hcount p hp).2.1
      exact coverlist_two_low_sum ps t q cost true
        (fun p hp => (hmin p hp).1) hT hQ (by simp; exact_mod_cast (Hcap.trans H6))
        h₄ (fun p hp H5 => (h₅ p hp H5).2)
    · have H8 : lowPairUnits i j ≤ 8 := by
        simp [lowPairUnits,Hlo.1,Hlo.2] <;> omega
      have hT (p : P) (hp : p ∈ ps) : t p ≤ 8 := by
        rw [hlow Hlo p hp]
        exact (hcount p hp).1.trans H8
      have hQ (p : P) (hp : p ∈ ps) : q p ≤ 0 := by
        simpa [pairTwoCount,Hi,Hj] using (hcount p hp).2.1
      exact coverlist_two_low_sum ps t q cost false
        (fun p hp => (hmin p hp).1) hT hQ (by simp; exact_mod_cast (Hcap.trans H8))
        h₄ (fun p hp H5 => (h₅ p hp H5).2)
  · have H4 : lowPairUnits i j ≤ 4 := by
      unfold lowPairUnits
      by_cases Hi : i ≤ 4 <;> by_cases Hj : j ≤ 4 <;> simp [Hi,Hj] <;> omega
    exact coverlist_two_with_high ps t m cost hmin
      (fun p hp => (hcount p hp).1.trans H4) hpos (by exact_mod_cast (hcap.trans H4))
      h₄ (fun p hp H => (h₅ p hp H).1)

#print axioms coverlist_two_with_high
#print axioms coverlist_pair_profile
end
end FKS
