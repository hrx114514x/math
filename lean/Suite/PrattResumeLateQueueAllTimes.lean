import Suite.PrattV14LateQueue

namespace Pratt
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 950000

def phiLateLabelUnion (n k K : ℕ) : Finset ℕ :=
  (Finset.Icc k K).biUnion (fun j => (phiAt n j).primeFactors)

theorem phiLife_mono (n p : ℕ) {j K : ℕ} (h : j≤K) :
    phiLife n j p≤phiLife n K p := by
  apply Finset.card_le_card
  intro s hs
  obtain ⟨hsj,ha⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have H := Finset.mem_range.mp hsj; omega),ha⟩

/-- The full set of actual prime labels occurring at any Euler time from
k through K satisfies the same source bound as a single time. This is
the strengthening used for the manuscript's uniform late factor window. -/
theorem totient_late_queue_all_times {n : ℕ} (hn : 0<n) (k K : ℕ) :
    ((k+1 : ℕ):ℝ)*((phiLateLabelUnion n k K).card:ℝ) ≤
      (2/Real.log 2)*(initialHeight n:ℝ)^2*Real.log n := by
  classical
  let S := (Finset.range (n+1)).filter Nat.Prime
  let B := S.filter (fun p => k + 1 ≤ initialHeight n * phiLife n K p)
  have hS : phiLateLabelUnion n k K ⊆ B.biUnion descendantLabels := by
    intro q hq
    obtain ⟨j,hj,hqj⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨p,hp,hpn,hLong,hDesc⟩ := phiActive_long_descendant hn j q hqj
    obtain ⟨hkj,hjK⟩ := Finset.mem_Icc.mp hj
    have hLift : k+1 ≤ initialHeight n * phiLife n K p :=
      (Nat.succ_le_succ hkj).trans (hLong.trans (Nat.mul_le_mul_left _ (phiLife_mono n p hjK)))
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩,hLift⟩,hDesc⟩
  have hct : (phiLateLabelUnion n k K).card ≤ ∑ p ∈ B,(descendantLabels p).card :=
    (Finset.card_le_card hS).trans Finset.card_biUnion_le
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 ≤ 2/Real.log 2 := div_nonneg (by norm_num) h₂.le
  have hH : 0 ≤ (initialHeight n:ℝ) := by positivity
  have hdom : (∑ p ∈ B, (phiLife n K p:ℝ)*Real.log p) ≤
      (initialHeight n:ℝ)*Real.log n := by
    apply le_trans _ (phiLifetime_budget hn K)
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro p hp _
    have hpp := (Finset.mem_filter.mp hp).2.one_lt
    exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hpp.le))
  calc
    _ ≤ ((k+1:ℕ):ℝ)*(∑ p ∈ B,(descendantLabels p).card : ℕ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hct) (by positivity)
    _ = ∑ p ∈ B, ((k+1:ℕ):ℝ)*((descendantLabels p).card:ℝ) := by
      push_cast
      rw [Finset.mul_sum]
    _ ≤ ∑ p ∈ B, ((2/Real.log 2)*(initialHeight n:ℝ))*((phiLife n K p:ℝ)*Real.log p) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hS,hLong⟩ := Finset.mem_filter.mp hp
      have hP := (Finset.mem_filter.mp hS).2
      have HL : ((k+1:ℕ):ℝ) ≤ (initialHeight n:ℝ)*(phiLife n K p:ℝ) := by exact_mod_cast hLong
      have HC := descendantLabels_log_bound p hP
      have hmul := mul_le_mul HL HC (by positivity : 0≤((descendantLabels p).card:ℝ)) (by positivity :
        0≤(initialHeight n:ℝ)*(phiLife n K p:ℝ))
      convert hmul using 1 <;> ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have H := mul_le_mul_of_nonneg_left hdom (mul_nonneg hC hH)
      convert H using 1 <;> ring


#print axioms totient_late_queue_all_times
end
end Pratt
