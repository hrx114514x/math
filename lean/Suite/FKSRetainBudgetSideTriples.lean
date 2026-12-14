import Suite.FKSRetainBudgetSideProfiles

namespace FKS
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false
variable {P : Type} [DecidableEq P]

def lowTripleUnits (i j k : ℕ) : ℕ :=
  lowPairUnits i j + if k ≤ 4 then k else 0

def tripleOtherUnits (i j k : ℕ) : ℕ :=
  pairOtherUnits i j + if k = 2 then 0 else k

/-- The rank-list interface’s last finite step: exactly two rank profiles
can fail a 1/400 saving, and only (2,2,3) with a positive six-leaf charge
can produce a negative saving. -/
theorem coverlist_triple_profile (ps : Finset P) (t m q : P → ℕ) (cost : P → ℝ)
    (i j k : ℕ) (hi : 2 ≤ i) (hij : i ≤ j) (hjk : j ≤ k)
    (hmin : ∀ p ∈ ps, 4 ≤ t p ∧ 4 ≤ m p)
    (hcap : (∑ p ∈ ps, (m p-1 : ℕ)) ≤ lowTripleUnits i j k)
    (hfee : (∑ p ∈ ps, cost p) ≤ componentSideFee i + componentSideFee j + componentSideFee k)
    (hcounts : ∀ p ∈ ps, m p ≤ lowTripleUnits i j k ∧
      q p ≤ 2*(pairTwoCount i j + if k = 2 then 1 else 0) ∧
      q p ≤ (pairTwoCount i j + if k = 2 then 1 else 0)+1 ∧
      t p ≤ q p+tripleOtherUnits i j k)
    (hlow : k ≤ 4 → ∀ p ∈ ps, t p = m p)
    (h222 : k = 2 → (∑ p ∈ ps, cost p) = 0)
    (h₄ : ∀ p ∈ ps, t p = 4 → cost p ≤ 1/160)
    (h₅ : ∀ p ∈ ps, 5 ≤ t p → cost p ≤ coverlistR (t p) (q p)) :
    let R := ∑ p ∈ ps, cost p
    let D := rankPenalty i+rankPenalty j+rankPenalty k-R
    let six := ∃ p ∈ ps, t p = 6
    R ≤ 1/5 ∧ -1/400 ≤ D ∧
      (D < 1/400 → k = 2 ∨ (i = 2 ∧ j = 2 ∧ k = 3 ∧ six)) ∧
      (D < 0 → i = 2 ∧ j = 2 ∧ k = 3 ∧ six) := by
  dsimp only
  by_cases Hhi : 5 ≤ k
  · obtain ⟨H₁,H₂⟩ := coverlist_three_with_high i j k _ hi (by omega) Hhi hfee
    refine ⟨H₁,by linarith only [H₂],fun h => ?_,fun h => ?_⟩
    · linarith only [H₂,h]
    · linarith only [H₂,h]
  have hk : k ≤ 4 := by omega
  have hTcap : (∑ p ∈ ps, (t p-1 : ℕ)) ≤ lowTripleUnits i j k := by
    calc
      _ = ∑ p ∈ ps, (m p-1 : ℕ) := Finset.sum_congr rfl (fun p hp => by rw [hlow hk p hp])
      _ ≤ _ := hcap
  by_cases H2 : k = 2
  · have Hi : i = 2 := by omega
    have Hj : j = 2 := by omega
    rw [h222 H2,Hi,Hj,H2]
    norm_num [rankPenalty,starSurcharge]
  by_cases H23 : j = 2 ∧ k = 3
  · obtain ⟨Hj,Hk⟩ := H23
    have Hi : i = 2 := by omega
    subst i; subst j; subst k
    have ht (p : P) (hp : p ∈ ps) : 4 ≤ t p ∧ t p ≤ 6 := by
      have Hq := (hcounts p hp).2.2.1
      have Ht := (hcounts p hp).2.2.2
      norm_num [pairTwoCount,tripleOtherUnits,pairOtherUnits] at Hq Ht
      exact ⟨(hmin p hp).1,by omega⟩
    have hq (p : P) (hp : p ∈ ps) : q p ≤ 3 := by
      have Hq := (hcounts p hp).2.2.1
      norm_num [pairTwoCount] at Hq
      exact Hq
    have hc' : (∑ p ∈ ps, (t p-1 : ℕ)) ≤ 7 := by
      simpa [lowTripleUnits,lowPairUnits] using hTcap
    obtain ⟨HR,HR'⟩ := coverlist_223_costs ps t q cost ht hq (by exact_mod_cast hc') h₄ h₅
    norm_num [rankPenalty,starSurcharge]
    refine ⟨by linarith only [HR],by linarith only [HR],fun H => ?_,fun H => ?_⟩ <;>
      by_contra Hsix <;> push_neg at Hsix <;>
      have HX := HR' Hsix <;> linarith only [HX,H]
  · let p := pairTwoCount i j
    have hTyp : 3 ≤ j ∨ k = 4 := by omega
    have hmax (v : P) (hv : v ∈ ps) : t v ≤ if p = 2 then 7 else 12 := by
      by_cases H : p = 2
      · rw [if_pos H]
        have Hq := (hcounts v hv).2.2.1
        have Ht := (hcounts v hv).2.2.2
        have Hij : i=2 ∧ j=2 := by
          unfold p pairTwoCount at H
          by_cases Hi : i=2 <;> by_cases Hj : j=2 <;> simp [Hi,Hj] at H ⊢
        simp only [H2,if_false,add_zero,show pairTwoCount i j = 2 from H] at Hq
        simp [tripleOtherUnits,pairOtherUnits,Hij.1,Hij.2,H2] at Ht
        omega
      · rw [if_neg H, hlow hk v hv]
        have HL := (hcounts v hv).1
        unfold lowTripleUnits lowPairUnits at HL
        simp [hk,show i ≤ 4 by omega,show j ≤ 4 by omega] at HL
        omega
    have hq (v : P) (hv : v ∈ ps) : q v ≤ if p = 0 then 0 else p+1 := by
      by_cases H : p = 0
      · rw [if_pos H]
        have Hq := (hcounts v hv).2.1
        simpa [H2,show pairTwoCount i j = 0 from H] using Hq
      · rw [if_neg H]
        simpa [H2,p] using (hcounts v hv).2.2.1
    have Hcap : (∑ p ∈ ps, (t p-1 : ℕ)) ≤ (i:ℝ)+j+k := by
      have H : (∑ p ∈ ps, (t p-1 : ℕ)) ≤ i+j+k := by
        simpa [lowTripleUnits,lowPairUnits,hk,show i ≤ 4 by omega,show j ≤ 4 by omega] using hTcap
      exact_mod_cast H
    obtain ⟨HR,HD⟩ := coverlist_three_low_typical ps t q cost i j k
      ⟨hi,hij,hjk,hk⟩ hTyp p rfl (fun v hv => (hmin v hv).1) hmax hq Hcap h₄ h₅
    refine ⟨HR,by linarith only [HD],fun H => ?_,fun H => ?_⟩ <;> linarith only [HD,H]

#print axioms coverlist_triple_profile
end
end FKS
