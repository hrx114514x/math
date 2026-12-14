import Suite.PrattResumeEulerTimeBounds

namespace Pratt
open scoped BigOperators
open Classical
noncomputable section
set_option maxHeartbeats 4000000

def prattEulerWindowLabels (S : Finset ℕ) (n lo hi : ℕ) : Finset ℕ :=
  S ∩ phiLateLabelUnion n lo (min hi n)

def prattEulerLargeLife (S : Finset ℕ) (n : ℕ) (B : ℝ) : Finset ℕ :=
  S.filter (fun q=>B < (prattEulerLife n q:ℝ))

theorem pratt_euler_window_labels_mem (S : Finset ℕ) (n lo hi q : ℕ) (hn : 0<n) :
    q∈prattEulerWindowLabels S n lo hi ↔
    q∈S ∧ ∃ k : ℕ,lo≤k ∧ k≤hi ∧ phiActive n k q := by
  unfold prattEulerWindowLabels phiLateLabelUnion
  rw [Finset.mem_inter,Finset.mem_biUnion]
  constructor
  · rintro ⟨hq,k,hk,hA⟩
    obtain ⟨hLo,hHi⟩ := Finset.mem_Icc.mp hk
    exact ⟨hq,k,hLo,hHi.trans (Nat.min_le_left _ _),hA⟩
  · rintro ⟨hq,k,hLo,hHi,hA⟩
    have HK := (pratt_euler_prime_times_mem n q k hn).mpr hA
    have Hn := Finset.mem_range.mp (Finset.mem_filter.mp HK).1
    exact ⟨hq,k,Finset.mem_Icc.mpr ⟨hLo,le_min hHi Hn.le⟩,hA⟩

/-- Late first/last failures can be charged to the single actual late
union, not to a sum of many upper bounds at separate late times. -/
theorem pratt_euler_late_window_card (S : Finset ℕ) (n K : ℕ) (hn : 0<n) :
    ((K+1:ℕ):ℝ)*(prattEulerWindowLabels S n K n).card≤
      (2/Real.log 2)*(initialHeight n:ℝ)^2*Real.log n := by
  have H := totient_late_queue_all_times hn K n
  rw [prattEulerWindowLabels,min_self]
  apply (mul_le_mul_of_nonneg_left _ (by positivity)).trans H
  exact_mod_cast (Finset.card_le_card Finset.inter_subset_right)

theorem pratt_euler_early_window_card (S : Finset ℕ) (n K : ℕ) (hn : 0<n) :
    (prattEulerWindowLabels S n 0 K).card≤(S∩n.primeFactors).card+
      ∑ i∈Finset.Icc 1 K,(phiAt n i).primeFactors.card := by
  have hS : prattEulerWindowLabels S n 0 K ⊆
      (S∩n.primeFactors) ∪ (Finset.Icc 1 K).biUnion (fun i=>(phiAt n i).primeFactors) := by
    intro q hq
    obtain ⟨hq,i,_,hi,hA⟩ := (pratt_euler_window_labels_mem S n 0 K q hn).mp hq
    cases i with
    | zero => exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hq,hA⟩)
    | succ i => exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i+1,Finset.mem_Icc.mpr ⟨Nat.succ_pos _,hi⟩,hA⟩)
  exact (Finset.card_le_card hS).trans (Finset.card_union_le _ _ |>.trans
    (Nat.add_le_add_left Finset.card_biUnion_le _))

/-- Weighted deterministic Markov for the source's large lifetime
exceptions, from the actual totient queue log budget. -/
theorem pratt_euler_large_life_card (S : Finset ℕ) (n : ℕ) (B W : ℝ)
    (hn : 0<n) (hB : 0≤B) (hW : 0≤W) (hS : ∀ q∈S,W≤Real.log q) :
    (B*W)*(prattEulerLargeLife S n B).card≤(initialHeight n:ℝ)*Real.log n := by
  let A := prattEulerLargeLife S n B
  let U := (Finset.range (n+1)).filter Nat.Prime
  have hSub : A⊆U := by
    intro q hq
    have hT := (Finset.mem_filter.mp hq).2
    have hPos : 0<(prattPrimeTimes Nat.totient n q).card := by
      have HH : (0:ℝ)<(prattEulerLife n q:ℝ) := hB.trans_lt hT
      exact_mod_cast HH
    obtain ⟨k,hk⟩ := Finset.card_pos.mp hPos
    have hA := (pratt_euler_prime_times_mem n q k hn).mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (phiActive_le hA)),phiActive_prime hA⟩
  calc
    _ = ∑ _q∈A, B*W := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ q∈A,(prattEulerLife n q:ℝ)*Real.log q := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hqs,hL⟩ := Finset.mem_filter.mp hq
      exact mul_le_mul hL.le (hS q hqs) hW (by positivity)
    _ ≤ ∑ q∈U,(prattEulerLife n q:ℝ)*Real.log q :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub (fun q hq _=>by
        have hp := (Finset.mem_filter.mp hq).2
        exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hp.one_lt.le)))
    _ ≤ _ := pratt_euler_lifetime_log_budget n hn

#print axioms pratt_euler_late_window_card
#print axioms pratt_euler_early_window_card
#print axioms pratt_euler_large_life_card
end
end Pratt
