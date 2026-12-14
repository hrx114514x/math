import Suite.PrattV40QuantitativeActualFixedPivotCrossBudget
import Suite.PrattV40QuantitativeActualFixedPivotSameBudget
import Suite.PrattV40QuantitativeActualMultiRetainedMarkGate
import Suite.PrattV40QuantitativeActualRetainedParentRecipLoad
import Suite.PrattV40QuantitativeSourceMultiCutoff

namespace QuantitativePratt
open Filter Classical
open scoped BigOperators ENNReal
noncomputable section

set_option maxHeartbeats 850000 in
/-- The real retained pivot has the required countable continuation gap. -/
theorem actual_multi_surviving_pivot_gap (eta : ℝ) (hη : eta < 1/100) :
    ∀ᶠ n : ℕ in atTop, ∀ (P L : Finset ℕ) (hLP : L ⊆ P)
      (hP : ∀ p ∈ P,p.Prime) (hL : ∀ p ∈ L,p.Prime) (h2 : 2 ∈ L)
      (hLdef : L = P.filter (fun p : ℕ => (p:ℝ) ≤ Real.sqrt n))
      (μ : ℝ) (hμ : 1/2 ≤ μ) (hμ' : μ ≤ Real.sqrt (Real.log n))
      (m : ℕ) (b : Pratt.PrattFKLState P) (Q : Finset ℕ) (hn : 0<n),
      let k := ⌈μ⌉₊
      let s := ⌈10*Real.log n/μ⌉₊
      let J := ⌊Real.log n/μ⌋₊
      let T := sourceTargetPrimeUnion n k
      let c := restrictFKLState hLP b
      let G (c : Pratt.PrattFKLState L) := sourceMultiVirtualFinset hL h2 m c n eta s
      let ρ (c : Pratt.PrattFKLState L) := fun t : SmoothHistory L hL m c => (smoothHistoryWeight hL m c t).toReal
      let C (c : Pratt.PrattFKLState L) (j : ℕ) := sourceActualSolidOffset hL m c j
      let hpT := fun p hp => (source_target_union_primes n k p hp).1
      let U := fun c => sourceFullSingleClockMarks T hpT (G c) (ρ c) (fun a => C c (s+a+1)) J
      let M := fun c => sourceFullPairClockMarks T hpT (G c) (ρ c) (fun a => C c (s+a+1)) J
      ∀ (hQ : Q ⊆ Finset.range k) (hT : ∀ i < k,sourceTargetPrimeInterval n i ⊆ P),
      k ≤ 2*Q.card → s+J ≤ m →
      SourceParentRetainedAtPivot hP hLP n k hn Q hQ hT b U M →
      (∑' t : SmoothHistory P hP m b,
        if SourceMultiContinuationBudget hP m b n eta s t then smoothHistoryWeight hP m b t else 0) ≤
          ENNReal.ofReal (1-1/33554432) := by
  have hR := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [actual_fixed_pivot_cross_prime_budget eta hη,
    hR.eventually (actual_fixed_pivot_same_prime_budget eta hη),
    source_multi_actual_interval_budgets,eventually_ge_atTop (4:ℕ),
    hR.eventually (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4:ℝ))),
    hR.eventually actual_multi_literal_clock_block_length] with n hCross hSame hGr hn4 hv4 hClock
  intro P L hLP hP hL h2 hLdef μ hμ hμ' m b Q hn k s J T G ρ C hpT U M hQ hT hKQ hFit A
  let c := restrictFKLState hLP b
  let S := sourceRetainedParentGroups A
  let R := Q.biUnion S
  let W := (Finset.range J).image (fun a => s+a+1)
  let F := R.product W
  let B := sourceIsParentMarkedPair hP b (M c)
  let d (i j : P×ℕ) := sourceFiniteJointMass (G c) (ρ c) (C c i.2) (C c j.2)
    i.1.val j.1.val (normalizedFKLState b i.1) (normalizedFKLState b j.1)
  letI hz : ∀ p : P, NeZero p.val := fun p => ⟨(hP _ p.property).ne_zero⟩
  let X := sourceParentPivotDigit hP b
  let mark (i j : P×ℕ) := (X i.1,X j.1) ∈ sourcePairMarkDigits (G c)
    i.1.val j.1.val (ρ c) (C c i.2) (C c j.2)
  let nk := (1000:ℕ)^(k-1)*n
  have hnk : 1 ≤ nk := Nat.succ_le_of_lt (Nat.mul_pos (pow_pos (by decide) _) hn)
  have hTop := (hClock μ hμ hμ').1
  have hN : (nk:ℝ) = (1000:ℝ)^(k-1)*n := by dsimp [nk]; push_cast; rfl
  rw [← hN] at hTop
  obtain ⟨hk,hK,hJ⟩ := source_multi_group_and_time_cutoffs n μ hn4 hμ hμ'
  have hJ' : (W.card:ℝ) ≤ 2*Real.log n := by
    dsimp only [W]
    rw [Finset.card_image_of_injective _ (fun _ _ e => by omega),Finset.card_range]
    exact hJ
  have hR (p : P) (hp : p ∈ R) : p.val ∈ T := by
    obtain ⟨i,hi,hp⟩ := Finset.mem_biUnion.mp hp
    exact source_retained_member_in_global A hi hp
  have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
  have hSel (p : P) (hp : p ∈ R) : p.val ∉ L ∧ (n:ℝ) ≤ p.val ∧ p.val ≤ 2*nk := by
    obtain ⟨hpr,hlo,hhi⟩ := source_target_union_primes n k p.val (hR p hp)
    have HH : (n:ℝ) ≤ p.val := by exact_mod_cast hlo
    refine ⟨?_,HH,hhi⟩
    rw [hLdef]
    exact source_target_prime_outside_low n hn1 P p.val HH
  have hw (j : ℕ) (hj : j ∈ W) : s ≤ j ∧ j ≤ m := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hj
    have Ha := Finset.mem_range.mp ha
    omega
  have hSameB := hSame P L hLP hP hL h2 m b R W nk s hnk hTop hSel hw hJ'
  have hCrossB := hCross P L hLP hP hL h2 m b k s J Q hQ hT hn hFit hTop hJ hK A
  have Hclock := source_multi_short_clock (Real.log n) μ hv4 hμ hμ'
  have hLoad := source_actual_retained_parent_reciprocal_load A J s (by linarith)
    hKQ Hclock.1 Hclock.2.1 (fun i hi => ⟨(hGr μ hμ hμ' i (Finset.mem_range.mp (hQ hi))).1,
      (hGr μ hμ hμ' i (Finset.mem_range.mp (hQ hi))).2.1⟩)
  apply actual_multi_fixed_pivot_from_retained_marks hLP hP hL h2 m b R J s n eta hn1
    (by linarith) hLdef (fun p hp => (hSel p hp).2.1) hFit hLoad.1 hLoad.2
  · intro i hi
    obtain ⟨hp,ht⟩ := Finset.mem_product.mp hi
    obtain ⟨a,ha,hp⟩ := Finset.mem_biUnion.mp hp
    have H := source_retained_parent_single_unmarked A a ha i.1 hp
    exact source_full_single_marks_avoid_time (G c) (ρ c) (C c) hP hpT b i.1
      (source_retained_member_in_global A ha hp) s J i.2 ht H
  · exact hSameB
  · refine (Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => ?_))).trans hCrossB
    obtain ⟨hpi,hti⟩ := Finset.mem_product.mp hi
    obtain ⟨hpj,htj⟩ := Finset.mem_product.mp hj
    change (if i.1≠j.1 ∧ mark i j then d i j else 0) ≤
      (if B i.1 j.1 then d i j else 0)
    by_cases hm : i.1≠j.1 ∧ mark i j
    · have hB : B i.1 j.1 := source_full_pair_marks_cover_time (G c) (ρ c) (C c) hP hpT b
        i.1 j.1 (hR _ hpi) (hR _ hpj) hm.1 s J i.2 j.2 hti htj hm.2
      simp only [if_pos hm,if_pos hB,le_refl]
    · rw [if_neg hm]
      split_ifs
      · exact sourceFiniteJointMass_nonneg _ _ (fun _ _ => ENNReal.toReal_nonneg) _ _ _ _ _ _
      · exact le_rfl

#print axioms actual_multi_surviving_pivot_gap
end
end QuantitativePratt
